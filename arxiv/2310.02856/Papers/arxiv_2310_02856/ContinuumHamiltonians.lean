module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ContinuumOperators

import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Continuum Self-Adjoint Hamiltonians via Multi-Operator Kato Forms

This module constructs the self-adjoint nonnegative continuum Hamiltonians from Section 2 of
Andrew Osborne, Chao Yin, and Andrew Lucas, *Locality bounds for quantum dynamics at low energy*
(`arXiv:2310.02856`), in Lean with standard axioms:

1. **Multi-operator Kato closed-form construction**: `katoFormSubmodule`, unconditional
   $L^1_{\mathrm{loc}}$ smooth-compact-support form-core density
   `dense_katoFormSubmodule_of_locallyIntegrable`, and closed nonnegative form operator
   `katoFormOperator` via `MagneticSchrodinger.formOperator` on `PiLp 2`.
2. **Continuum self-adjoint nonnegative Hamiltonians**:
   - `continuumHamiltonian1D`: $H = p^\alpha f(x) p^\alpha + V(x)$ on $L^2(\mathbb{R})$.
   - `continuumHamiltonianEven`: $H = p^\alpha f(x) p^\alpha + V(x)$ on $L^2(\mathbb{R}^d)$ for
     even $\alpha$.
   - `continuumHamiltonianOdd`: $H = \sum_{j=1}^d p^{\alpha-1} p_j f(x) p_j p^{\alpha-1} + V(x)$
     on $L^2(\mathbb{R}^d)$ for odd $\alpha$.
   Together with self-adjointness, nonnegativity, kinetic lower bounds
   `a ‖p^α u‖² ≤ Re ⟪u, H u⟫`, and classical Schwartz-space actions.

## Main declarations

* `Papers.arxiv_2310_02856.katoFormSubmodule`, `Papers.arxiv_2310_02856.katoFormOperator`,
  `Papers.arxiv_2310_02856.dense_katoFormSubmodule_of_locallyIntegrable`
* `Papers.arxiv_2310_02856.continuumHamiltonian1D`,
  `Papers.arxiv_2310_02856.isSelfAdjoint_continuumHamiltonian1D`,
  `Papers.arxiv_2310_02856.kinetic_le_continuumHamiltonian1D`
* `Papers.arxiv_2310_02856.continuumHamiltonianEven`,
  `Papers.arxiv_2310_02856.isSelfAdjoint_continuumHamiltonianEven`,
  `Papers.arxiv_2310_02856.kinetic_le_continuumHamiltonianEven`
* `Papers.arxiv_2310_02856.continuumHamiltonianOdd`,
  `Papers.arxiv_2310_02856.isSelfAdjoint_continuumHamiltonianOdd`,
  `Papers.arxiv_2310_02856.kinetic_le_continuumHamiltonianOdd`

## Source correspondence

* `main.tex`, Section 2, lines 153–344:
  - Subsection 2.1: `\label{eqn:contham}`, `\label{eqn:pbound}`.
  - Subsection 2.2: even-$\alpha$ Hamiltonian (line 289) and odd-$\alpha$ Hamiltonian (line 334).

## Formalization Notes

None in this module (the even-$\alpha$ velocity commutator erratum is formalized in
`ContinuumBoundsEven.lean`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology SchwartzMap
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv
  LinearPMap NNReal

namespace Papers.arxiv_2310_02856

/-! ### 1. Multi-Operator Kato Closed-Form Construction -/

section KatoFormConstruction

section BasicKatoForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multi-operator Kato form domain carrier `⋂ i, dom(T i) ∩ dom(V^{1/2})` for an indexed family
of operators `T : ι → H →ₗ.[ℂ] H` and a potential root `S = V^{1/2}`. -/
@[expose] def katoFormSubmodule {ι : Type*}
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) : Submodule ℂ H :=
  (⨅ i : ι, (T i).domain) ⊓ S.domain

private def katoGraphTarget (ι : Type*) :=
  WithLp 2 (H × WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))

private instance (ι : Type*) [Fintype ι] : NormedAddCommGroup (katoGraphTarget ι (H := H)) :=
  inferInstanceAs
    (NormedAddCommGroup (WithLp 2 (H × WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))))

private instance (ι : Type*) [Fintype ι] : InnerProductSpace ℂ (katoGraphTarget ι (H := H)) :=
  inferInstanceAs
    (InnerProductSpace ℂ (WithLp 2 (H × WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))))

private instance (ι : Type*) [Fintype ι] [CompleteSpace H] :
    CompleteSpace (katoGraphTarget ι (H := H)) :=
  inferInstanceAs
    (CompleteSpace (WithLp 2 (H × WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))))

/-- Membership in the `i`-th operator domain `(T i).domain` from membership in
`katoFormSubmodule T S`. -/
lemma mem_kato_T {ι : Type*} {T : ι → H →ₗ.[ℂ] H} {S : H →ₗ.[ℂ] H}
    {u : H} (hu : u ∈ katoFormSubmodule T S) (i : ι) : u ∈ (T i).domain :=
  (Submodule.mem_iInf _).mp hu.1 i

private def katoGraphEmbed {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    katoFormSubmodule T S →ₗ[ℂ] katoGraphTarget ι (H := H) where
  toFun u := WithLp.toLp 2 ((u : H), WithLp.toLp 2
    (S ⟨(u : H), u.2.2⟩, WithLp.toLp 2 fun i ↦ T i ⟨(u : H), mem_kato_T u.2 i⟩))
  map_add' u v := by
    apply (WithLp.linearEquiv 2 ℂ _).injective
    ext1
    · rfl
    · apply (WithLp.linearEquiv 2 ℂ _).injective
      ext1
      · exact S.map_add ⟨u, u.2.2⟩ ⟨v, v.2.2⟩
      · apply (WithLp.linearEquiv 2 ℂ _).injective
        funext i
        exact (T i).map_add ⟨u, mem_kato_T u.2 i⟩ ⟨v, mem_kato_T v.2 i⟩
  map_smul' c u := by
    apply (WithLp.linearEquiv 2 ℂ _).injective
    ext1
    · rfl
    · apply (WithLp.linearEquiv 2 ℂ _).injective
      ext1
      · exact S.map_smul c ⟨u, u.2.2⟩
      · apply (WithLp.linearEquiv 2 ℂ _).injective
        funext i
        exact (T i).map_smul c ⟨u, mem_kato_T u.2 i⟩

private lemma katoGraphEmbed_injective {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    Function.Injective (katoGraphEmbed T S) := by
  intro u v huv
  apply Subtype.ext
  exact congrArg (fun z : katoGraphTarget ι (H := H) ↦ (WithLp.ofLp z).1) huv

private lemma isClosed_range_katoGraphEmbed {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (hT : ∀ i, (T i).IsClosed) (S : H →ₗ.[ℂ] H) (hS : S.IsClosed) :
    IsClosed (Set.range (katoGraphEmbed T S)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq w hseq hw
  choose u hu using hseq
  let pr1 : katoGraphTarget ι (H := H) →L[ℂ] H :=
    WithLp.fstL 2 ℂ H (WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))
  let pr2 : katoGraphTarget ι (H := H) →L[ℂ] WithLp 2 (H × PiLp 2 fun _ : ι ↦ H) :=
    WithLp.sndL 2 ℂ H (WithLp 2 (H × PiLp 2 fun _ : ι ↦ H))
  let pr21 : katoGraphTarget ι (H := H) →L[ℂ] H :=
    (WithLp.fstL 2 ℂ H (PiLp 2 fun _ : ι ↦ H)).comp pr2
  let pr22 : ι → (katoGraphTarget ι (H := H) →L[ℂ] H) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).toContinuousLinearMap.comp
        ((WithLp.sndL 2 ℂ H (PiLp 2 fun _ : ι ↦ H)).comp pr2))
  have hpr1 : ∀ x : katoFormSubmodule T S, pr1 (katoGraphEmbed T S x) = (x : H) := fun _ ↦ rfl
  have hpr21 : ∀ x : katoFormSubmodule T S,
      pr21 (katoGraphEmbed T S x) = S ⟨(x : H), x.2.2⟩ := fun _ ↦ rfl
  have hpr22 : ∀ (i : ι) (x : katoFormSubmodule T S),
      pr22 i (katoGraphEmbed T S x) = T i ⟨(x : H), mem_kato_T x.2 i⟩ := fun _ _ ↦ rfl
  have hu_lim : Tendsto (fun n ↦ (u n : H)) atTop (𝓝 (pr1 w)) := by
    have hp := (pr1.continuous.tendsto w).comp hw
    simpa only [Function.comp_def, ← hu, hpr1] using hp
  have hSu_lim : Tendsto (fun n ↦ S ⟨(u n : H), (u n).2.2⟩) atTop (𝓝 (pr21 w)) := by
    have hp := (pr21.continuous.tendsto w).comp hw
    simpa only [Function.comp_def, ← hu, hpr21] using hp
  have hS_mem : (pr1 w, pr21 w) ∈ S.graph :=
    hS.mem_of_tendsto (hu_lim.prodMk_nhds hSu_lim)
      (Eventually.of_forall fun n ↦ S.mem_graph ⟨(u n : H), (u n).2.2⟩)
  rcases S.mem_graph_iff.mp hS_mem with ⟨uS, huS_eq, hSu_eq⟩
  have hw1_S : pr1 w ∈ S.domain := by
    change (uS : H) = pr1 w at huS_eq; exact huS_eq ▸ uS.2
  have hT_mem : ∀ i : ι, (pr1 w, pr22 i w) ∈ (T i).graph := fun i ↦ by
    have hTi_lim : Tendsto (fun n ↦ T i ⟨(u n : H), mem_kato_T (u n).2 i⟩) atTop
        (𝓝 (pr22 i w)) := by
      have hp := ((pr22 i).continuous.tendsto w).comp hw
      simpa only [Function.comp_def, ← hu, hpr22] using hp
    exact (hT i).mem_of_tendsto (hu_lim.prodMk_nhds hTi_lim)
      (Eventually.of_forall fun n ↦ (T i).mem_graph ⟨(u n : H), mem_kato_T (u n).2 i⟩)
  have hw1_T : pr1 w ∈ ⨅ i : ι, (T i).domain :=
    (Submodule.mem_iInf _).mpr fun i ↦ by
      rcases (T i).mem_graph_iff.mp (hT_mem i) with ⟨uTi, huTi_eq, _⟩
      change (uTi : H) = pr1 w at huTi_eq
      exact huTi_eq ▸ uTi.2
  let u_lim : katoFormSubmodule T S := ⟨pr1 w, hw1_T, hw1_S⟩
  refine ⟨u_lim, ?_⟩
  apply (WithLp.linearEquiv 2 ℂ _).injective
  ext1
  · rfl
  · apply (WithLp.linearEquiv 2 ℂ _).injective
    ext1
    · change S ⟨pr1 w, hw1_S⟩ = pr21 w
      have hsub : (⟨pr1 w, hw1_S⟩ : S.domain) = uS := Subtype.ext huS_eq.symm
      rw [hsub]; exact hSu_eq
    · apply (WithLp.linearEquiv 2 ℂ _).injective
      funext i
      rcases (T i).mem_graph_iff.mp (hT_mem i) with ⟨uTi, huTi_eq, hTui_eq⟩
      change T i ⟨pr1 w, mem_kato_T u_lim.2 i⟩ = pr22 i w
      have hsub : (⟨pr1 w, mem_kato_T u_lim.2 i⟩ : (T i).domain) = uTi :=
        Subtype.ext huTi_eq.symm
      rw [hsub]; exact hTui_eq

/-- Multi-operator Kato form Hilbert space equipping `katoFormSubmodule T S` with the inner product
`⟪u, v⟫ + ⟪S u, S v⟫ + ∑ i, ⟪T_i u, T_i v⟫`. -/
private structure KatoFormSpace {ι : Type*}
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) where
  val : katoFormSubmodule T S

private def katoFormToTarget {ι : Type*} [Fintype ι]
    {T : ι → H →ₗ.[ℂ] H} {S : H →ₗ.[ℂ] H} (x : KatoFormSpace T S) :
    katoGraphTarget ι (H := H) :=
  katoGraphEmbed T S x.val

private instance {ι : Type*} (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    AddCommGroup (KatoFormSpace T S) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := congrArg KatoFormSpace.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg KatoFormSpace.mk (zero_add x.val)
  add_zero x := congrArg KatoFormSpace.mk (add_zero x.val)
  add_comm x y := congrArg KatoFormSpace.mk (add_comm x.val y.val)
  sub_eq_add_neg x y := congrArg KatoFormSpace.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg KatoFormSpace.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg KatoFormSpace.mk (succ_nsmul x.val n)
  zsmul_zero' x := congrArg KatoFormSpace.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg KatoFormSpace.mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg KatoFormSpace.mk (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := congrArg KatoFormSpace.mk (neg_add_cancel x.val)

private instance {ι : Type*} (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    Module ℂ (KatoFormSpace T S) where
  smul c x := ⟨c • x.val⟩
  one_smul x := congrArg KatoFormSpace.mk (one_smul ℂ x.val)
  mul_smul a b x := congrArg KatoFormSpace.mk (mul_smul a b x.val)
  smul_zero a := congrArg KatoFormSpace.mk (smul_zero a)
  smul_add a x y := congrArg KatoFormSpace.mk (smul_add a x.val y.val)
  add_smul a b x := congrArg KatoFormSpace.mk (add_smul a b x.val)
  zero_smul x := congrArg KatoFormSpace.mk (zero_smul ℂ x.val)

private instance {ι : Type*} (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    Module ℝ (KatoFormSpace T S) :=
  Module.compHom (KatoFormSpace T S) (algebraMap ℝ ℂ)

private instance {ι : Type*} (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    IsScalarTower ℝ ℂ (KatoFormSpace T S) :=
  ⟨fun r c x ↦ congrArg KatoFormSpace.mk (algebraMap_smul ℂ r c ▸ mul_smul (r : ℂ) c x.val)⟩

private instance {ι : Type*} [Fintype ι] (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    NormedAddCommGroup (KatoFormSpace T S) :=
  NormedAddCommGroup.induced (KatoFormSpace T S) (katoGraphTarget ι (H := H))
    ({ toFun := katoFormToTarget (H := H)
       map_add' := fun x y ↦ (katoGraphEmbed T S).map_add x.val y.val
       map_zero' := (katoGraphEmbed T S).map_zero } :
      KatoFormSpace T S →+ katoGraphTarget ι (H := H))
    (fun _ _ h ↦ congrArg KatoFormSpace.mk (katoGraphEmbed_injective T S h))

private instance {ι : Type*} [Fintype ι] (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    NormedSpace ℂ (KatoFormSpace T S) where
  norm_smul_le c x := by
    change ‖katoGraphEmbed T S (c • x.val)‖ ≤ ‖c‖ * ‖katoGraphEmbed T S x.val‖
    rw [(katoGraphEmbed T S).map_smul, norm_smul]

private instance {ι : Type*} [Fintype ι] (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    InnerProductSpace ℂ (KatoFormSpace T S) where
  inner x y := ⟪katoFormToTarget x, katoFormToTarget y⟫_ℂ
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (katoFormToTarget x)
  conj_inner_symm x y := inner_conj_symm (katoFormToTarget x) (katoFormToTarget y)
  add_left x y z := by
    change ⟪katoGraphEmbed T S (x.val + y.val), katoFormToTarget z⟫_ℂ = _
    rw [(katoGraphEmbed T S).map_add, inner_add_left]
    rfl
  smul_left x y c := by
    change ⟪katoGraphEmbed T S (c • x.val), katoFormToTarget y⟫_ℂ = _
    rw [(katoGraphEmbed T S).map_smul, inner_smul_left]
    rfl

private lemma completeSpace_katoFormSpace [CompleteSpace H] {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (hT : ∀ i, (T i).IsClosed) (S : H →ₗ.[ℂ] H) (hS : S.IsClosed) :
    CompleteSpace (KatoFormSpace T S) := by
  have hiso : Isometry (katoFormToTarget (T := T) (S := S)) := fun _ _ ↦ rfl
  have hcl : IsClosed (Set.range (katoFormToTarget (T := T) (S := S))) := by
    have hr : Set.range (katoFormToTarget (T := T) (S := S)) = Set.range (katoGraphEmbed T S) := by
      ext z; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u⟩, hu⟩⟩
    rw [hr]; exact isClosed_range_katoGraphEmbed T hT S hS
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).mpr hcl.isComplete

private lemma katoForm_norm_sq {ι : Type*} [Fintype ι]
    {T : ι → H →ₗ.[ℂ] H} {S : H →ₗ.[ℂ] H} (x : KatoFormSpace T S) :
    ‖x‖ ^ 2 = ‖(x.val : H)‖ ^ 2 + ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 +
      ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2 := by
  have hn : ‖x‖ = ‖WithLp.toLp 2 ((x.val : H), WithLp.toLp 2
      (S ⟨(x.val : H), x.val.2.2⟩,
        WithLp.toLp 2 fun i ↦ T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩))‖ := rfl
  rw [hn, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change ‖(x.val : H)‖ ^ 2 + (‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 +
    ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2) = _
  ring

private def katoEmbedCLM {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) : KatoFormSpace T S →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (x.val : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), katoForm_norm_sq]
      change ‖(x.val : H)‖ ^ 2 ≤ _
      have h1 : 0 ≤ ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith

private def katoCoordCLM {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) (j : ι) : KatoFormSpace T S →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ T j ⟨(x.val : H), mem_kato_T x.val.2 j⟩
      map_add' := fun x y ↦
        (T j).map_add ⟨x.val, mem_kato_T x.val.2 j⟩ ⟨y.val, mem_kato_T y.val.2 j⟩
      map_smul' := fun c x ↦ (T j).map_smul c ⟨x.val, mem_kato_T x.val.2 j⟩ }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), katoForm_norm_sq]
      change ‖T j ⟨(x.val : H), mem_kato_T x.val.2 j⟩‖ ^ 2 ≤ _
      have h0 : 0 ≤ ‖(x.val : H)‖ ^ 2 + ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 := by positivity
      have hj : ‖T j ⟨(x.val : H), mem_kato_T x.val.2 j⟩‖ ^ 2 ≤
          ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun i : ι ↦ ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      linarith

private def katoPotCLM {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) : KatoFormSpace T S →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ S ⟨(x.val : H), x.val.2.2⟩
      map_add' := fun x y ↦ S.map_add ⟨x.val, x.val.2.2⟩ ⟨y.val, y.val.2.2⟩
      map_smul' := fun c x ↦ S.map_smul c ⟨x.val, x.val.2.2⟩ }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), katoForm_norm_sq]
      change ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 ≤ _
      have h0 : 0 ≤ ‖(x.val : H)‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith

private def katoSingleTermForm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (L : W →L[ℂ] H) (B : H →L[ℂ] H) : W →L⋆[ℂ] W →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪L x, B (L y)⟫_ℂ
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, inner_add_right]
          map_smul' := fun c y ↦ by rw [map_smul, map_smul, inner_smul_right]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        change ⟪L (x₁ + x₂), B (L y)⟫_ℂ = ⟪L x₁, B (L y)⟫_ℂ + ⟪L x₂, B (L y)⟫_ℂ
        rw [map_add, inner_add_left]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
        change ⟪L (c • x), B (L y)⟫_ℂ = (starRingEnd ℂ c) * ⟪L x, B (L y)⟫_ℂ
        rw [map_smul, inner_smul_left] }
    (‖L‖ * ‖B‖ * ‖L‖) fun x y ↦ by
      calc ‖⟪L x, B (L y)⟫_ℂ‖
          ≤ ‖L x‖ * ‖B (L y)‖ := norm_inner_le_norm _ _
        _ ≤ (‖L‖ * ‖x‖) * (‖B‖ * (‖L‖ * ‖y‖)) :=
            mul_le_mul (L.le_opNorm x)
              ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (L.le_opNorm y) (norm_nonneg B)))
              (norm_nonneg _) (by positivity)
        _ = ‖L‖ * ‖B‖ * ‖L‖ * ‖x‖ * ‖y‖ := by ring

private def katoSesqForm {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) :
    KatoFormSpace T S →L⋆[ℂ] KatoFormSpace T S →L[ℂ] ℂ :=
  (∑ i : ι, katoSingleTermForm (katoCoordCLM T S i) B) +
    katoSingleTermForm (katoPotCLM T S) (ContinuousLinearMap.id ℂ H)

private lemma katoSesqForm_apply {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (x y : KatoFormSpace T S) :
    katoSesqForm T S B x y =
      (∑ i : ι, ⟪T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩,
        B (T i ⟨(y.val : H), mem_kato_T y.val.2 i⟩)⟫_ℂ) +
      ⟪S ⟨(x.val : H), x.val.2.2⟩, S ⟨(y.val : H), y.val.2.2⟩⟫_ℂ := by
  simp only [katoSesqForm, add_apply, sum_apply]
  congr 1

private lemma katoEmbedCLM_inj {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H) :
    Function.Injective (katoEmbedCLM T S) :=
  fun _ _ h ↦ congrArg KatoFormSpace.mk (Subtype.ext h)

private lemma katoEmbedCLM_denseRange {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H)
    (hdense : Dense (katoFormSubmodule T S : Set H)) :
    DenseRange (katoEmbedCLM T S) := by
  have hr : Set.range (katoEmbedCLM T S) = (katoFormSubmodule T S : Set H) := by
    ext u; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.val.2, fun hu ↦ ⟨⟨⟨u, hu⟩⟩, rfl⟩⟩
  rwa [DenseRange, hr]

end BasicKatoForm

section CompleteKatoForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma re_inner_self_nonneg {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (w : H') : 0 ≤ (⟪w, w⟫_ℂ).re := by
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Self-adjoint nonnegative operator on `H` representing the closed form
`q(u, v) = ∑_i ⟪T_i u, B (T_i v)⟫ + ⟪S u, S v⟫` via `MagneticSchrodinger.formOperator`. -/
def katoFormOperator {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H)
    (hdense : Dense (katoFormSubmodule T S : Set H))
    (B : H →L[ℂ] H) : H →ₗ.[ℂ] H :=
  MagneticSchrodinger.formOperator (katoEmbedCLM T S) (katoSesqForm T S B)
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense)

/-- `katoFormOperator` is self-adjoint and nonnegative when every `T i` and `S` are closed and
`B` is self-adjoint with a positive lower bound `a > 0`. -/
theorem isSelfAdjoint_and_nonneg_katoFormOperator {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (hT : ∀ i, (T i).IsClosed)
    (S : H →ₗ.[ℂ] H) (hS : S.IsClosed)
    (hdense : Dense (katoFormSubmodule T S : Set H))
    (B : H →L[ℂ] H) (hB_sa : IsSelfAdjoint B)
    {a : ℝ} (ha : 0 < a) (hB_lb : ∀ w : H, a * ‖w‖ ^ 2 ≤ (⟪w, B w⟫_ℂ).re) :
    IsSelfAdjoint (katoFormOperator T S hdense B) ∧
      (katoFormOperator T S hdense B).IsNonnegative := by
  let _ : CompleteSpace (KatoFormSpace T S) := completeSpace_katoFormSpace T hT S hS
  have hB_sym : (B : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB_sa
  have hsym : ∀ x y : KatoFormSpace T S,
      starRingEnd ℂ (katoSesqForm T S B x y) = katoSesqForm T S B y x := fun x y ↦ by
    rw [katoSesqForm_apply, katoSesqForm_apply, map_add, map_sum, inner_conj_symm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_conj_symm]
    exact hB_sym (T i ⟨(y.val : H), mem_kato_T y.val.2 i⟩)
      (T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩)
  have hnn : ∀ x : KatoFormSpace T S, 0 ≤ (katoSesqForm T S B x x).re := fun x ↦ by
    rw [katoSesqForm_apply, Complex.add_re, Complex.re_sum]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (re_inner_self_nonneg _)
    exact (mul_nonneg ha.le (sq_nonneg _)).trans (hB_lb _)
  have hshift : ∃ α > 0, ∀ x : KatoFormSpace T S,
      α * ‖x‖ ^ 2 ≤ (katoSesqForm T S B x x).re + ‖katoEmbedCLM T S x‖ ^ 2 := by
    let α : ℝ := min 1 a
    refine ⟨α, lt_min zero_lt_one ha, fun x ↦ ?_⟩
    rw [katoForm_norm_sq, katoSesqForm_apply, Complex.add_re, Complex.re_sum]
    change α * _ ≤ _ + ‖(x.val : H)‖ ^ 2
    have hreS : (⟪S ⟨(x.val : H), x.val.2.2⟩, S ⟨(x.val : H), x.val.2.2⟩⟫_ℂ).re =
        ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
    rw [hreS]
    have hsum_le : α * ∑ i : ι, ‖T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩‖ ^ 2 ≤
        ∑ i : ι, (⟪T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩,
          B (T i ⟨(x.val : H), mem_kato_T x.val.2 i⟩)⟫_ℂ).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (mul_le_mul_of_nonneg_right (min_le_right 1 a) (sq_nonneg _)).trans (hB_lb _)
    have h0 : α * ‖(x.val : H)‖ ^ 2 ≤ 1 * ‖(x.val : H)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left 1 a) (sq_nonneg _)
    have hS_le : α * ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 ≤ 1 * ‖S ⟨(x.val : H), x.val.2.2⟩‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left 1 a) (sq_nonneg _)
    linarith
  rw [katoFormOperator]
  exact ⟨MagneticSchrodinger.isSelfAdjoint_formOperator
      (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) hsym hnn hshift,
    MagneticSchrodinger.formOperator_nonneg
      (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) hnn⟩

omit [CompleteSpace H] in
/-- Domain inclusion `dom(katoFormOperator T S hdense B) ≤ katoFormSubmodule T S`. -/
theorem domain_katoFormOperator_le {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H)
    (hdense : Dense (katoFormSubmodule T S : Set H))
    (B : H →L[ℂ] H) :
    (katoFormOperator T S hdense B).domain ≤ katoFormSubmodule T S := by
  intro u hu
  unfold katoFormOperator at hu
  obtain ⟨x, hx, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) ⟨u, hu⟩
  change (x.val : H) = u at hx
  exact hx ▸ x.val.2

omit [CompleteSpace H] in
/-- Sesquilinear form representation identity for `katoFormOperator`. -/
theorem inner_katoFormOperator_eq {ι : Type*} [Fintype ι]
    (T : ι → H →ₗ.[ℂ] H) (S : H →ₗ.[ℂ] H)
    (hdense : Dense (katoFormSubmodule T S : Set H))
    (B : H →L[ℂ] H) (u v : (katoFormOperator T S hdense B).domain) :
    ⟪(u : H), katoFormOperator T S hdense B v⟫_ℂ =
      (∑ i : ι, ⟪T i ⟨(u : H), mem_kato_T (domain_katoFormOperator_le T S hdense B u.2) i⟩,
        B (T i ⟨(v : H), mem_kato_T (domain_katoFormOperator_le T S hdense B v.2) i⟩)⟫_ℂ) +
      ⟪S ⟨(u : H), (domain_katoFormOperator_le T S hdense B u.2).2⟩,
        S ⟨(v : H), (domain_katoFormOperator_le T S hdense B v.2).2⟩⟫_ℂ := by
  let u' : (MagneticSchrodinger.formOperator (katoEmbedCLM T S) (katoSesqForm T S B)
      (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense)).domain := ⟨u.1, u.2⟩
  let v' : (MagneticSchrodinger.formOperator (katoEmbedCLM T S) (katoSesqForm T S B)
      (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense)).domain := ⟨v.1, v.2⟩
  obtain ⟨xu, hxu, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) u'
  obtain ⟨xv, hxv, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) v'
  change (xu.val : H) = (u : H) at hxu
  change (xv.val : H) = (v : H) at hxv
  have hform := MagneticSchrodinger.inner_formOperator_apply
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) v' hxv xu
  change ⟪(xu.val : H), katoFormOperator T S hdense B v⟫_ℂ = katoSesqForm T S B xu xv at hform
  rw [hxu] at hform
  rw [hform, katoSesqForm_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    · congr 1; exact Subtype.ext hxu
    · congr 1; congr 1; exact Subtype.ext hxv
  · congr 1
    · congr 1; exact Subtype.ext hxu
    · congr 1; exact Subtype.ext hxv

/-- Density of Schwartz functions inside `katoFormSubmodule T S` whenever every `T i` and `S`
contains `𝓢(E, ℂ)` in its domain. -/
theorem dense_schwartz_katoFormSubmodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*}
    (T : ι → Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (S : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (hT_sch : ∀ i (φ : 𝓢(E, ℂ)), φ.toLp 2 volume ∈ (T i).domain)
    (hS_sch : ∀ φ : 𝓢(E, ℂ), φ.toLp 2 volume ∈ S.domain) :
    Dense (katoFormSubmodule T S : Set (Lp ℂ 2 (volume : Measure E))) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨(Submodule.mem_iInf _).mpr fun i ↦ hT_sch i φ, hS_sch φ⟩

/-- Compactly supported smooth functions are dense in `Lp ℂ 2 (volume : Measure E)` and belong
to `katoFormSubmodule T (mulRealLp volume (fun x ↦ Real.sqrt (V x)))` whenever every `T i`
contains `𝓢(E, ℂ)` in its domain and `V` is nonnegative and locally integrable. -/
theorem dense_katoFormSubmodule_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*}
    (T : ι → Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (hT_sch : ∀ i (φ : 𝓢(E, ℂ)), φ.toLp 2 volume ∈ (T i).domain)
    {V : E → ℝ} (hV_loc : LocallyIntegrable V volume) (hV_nn : ∀ x, 0 ≤ V x) :
    Dense (katoFormSubmodule T
      (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x))) :
      Set (Lp ℂ 2 (volume : Measure E))) := by
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).mono ?_
  rintro f ⟨g, hfg, hg_cpt, hg_smooth⟩
  let φ : 𝓢(E, ℂ) := hg_cpt.toSchwartzMap hg_smooth
  have hφ_coe : (φ : E → ℂ) = g := by ext x; simp [φ]
  have hf_eq : f = φ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [hfg, φ.coeFn_toLp 2 volume] with x hx1 hx2
    rw [hx1, hx2, hφ_coe]
  rw [hf_eq, SetLike.mem_coe]
  refine ⟨(Submodule.mem_iInf _).mpr fun i ↦ hT_sch i φ, ?_⟩
  rw [SetLike.mem_coe, mem_mulRealLp_domain_iff]
  have hV_meas : AEMeasurable V volume := hV_loc.aestronglyMeasurable.aemeasurable
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ((Real.sqrt (V x) : ℝ) : ℂ) * (φ.toLp 2 volume : E → ℂ) x) volume :=
    ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp_aemeasurable
      hV_meas).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  obtain ⟨C, _, hC⟩ := φ.decay 0 0
  have hg_bd : ∀ x : E, ‖g x‖ ≤ C := fun x ↦ by simpa [hφ_coe] using hC x
  have hint_V : Integrable (Set.indicator (tsupport g) (fun x ↦ |V x|)) volume := by
    have hi : IntegrableOn V (tsupport g) volume := hV_loc.integrableOn_isCompact hg_cpt
    exact ((integrable_indicator_iff hg_cpt.isClosed.measurableSet).mpr hi).norm.congr
      (Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ tsupport g <;> simp [hx, Real.norm_eq_abs])
  refine (hint_V.mul_const (C ^ 2)).mono' (hmeas.norm.pow 2) ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), hx, hφ_coe, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  by_cases hxt : x ∈ tsupport g
  · rw [Set.indicator_of_mem hxt]
    have hsq_sqrt : Real.sqrt (V x) ^ 2 ≤ |V x| := by
      rw [Real.sq_sqrt (hV_nn x), abs_of_nonneg (hV_nn x)]
    have hsq_g : ‖g x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_bd x) 2
    exact mul_le_mul hsq_sqrt hsq_g (sq_nonneg _) (abs_nonneg _)
  · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxt
    rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero, Set.indicator_of_notMem hxt, zero_mul]

/-- Criterion placing a Schwartz function `φ.toLp 2 volume` in `dom(katoFormOperator)` and
identifying its operator image via variational pairing against `katoFormSubmodule`. -/
lemma schwartz_mem_katoFormOperator_domain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} [Fintype ι]
    (T : ι → Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (S : Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (hdense : Dense (katoFormSubmodule T S : Set (Lp ℂ 2 (volume : Measure E))))
    (B : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (φ : 𝓢(E, ℂ)) (hT_sch : ∀ i, φ.toLp 2 volume ∈ (T i).domain)
    (hS_sch : φ.toLp 2 volume ∈ S.domain)
    (f_H : Lp ℂ 2 (volume : Measure E))
    (hf : ∀ u : katoFormSubmodule T S,
      (∑ i : ι, ⟪T i ⟨(u : _), mem_kato_T u.2 i⟩, B (T i ⟨φ.toLp 2 volume, hT_sch i⟩)⟫_ℂ) +
        ⟪S ⟨(u : _), u.2.2⟩, S ⟨φ.toLp 2 volume, hS_sch⟩⟫_ℂ =
        ⟪(u : Lp ℂ 2 (volume : Measure E)), f_H⟫_ℂ) :
    φ.toLp 2 volume ∈ (katoFormOperator T S hdense B).domain ∧
      ∀ hmem : φ.toLp 2 volume ∈ (katoFormOperator T S hdense B).domain,
        katoFormOperator T S hdense B ⟨φ.toLp 2 volume, hmem⟩ = f_H := by
  let x₀ : KatoFormSpace T S := ⟨⟨φ.toLp 2 volume, (Submodule.mem_iInf _).mpr hT_sch, hS_sch⟩⟩
  have hmem : φ.toLp 2 volume ∈ (katoFormOperator T S hdense B).domain := by
    rw [katoFormOperator, MagneticSchrodinger.mem_formOperator_domain_iff]
    refine ⟨x₀, rfl, f_H, fun v ↦ ?_⟩
    change katoSesqForm T S B v x₀ = ⟪(v.val : Lp ℂ 2 (volume : Measure E)), f_H⟫_ℂ
    rw [katoSesqForm_apply]
    exact hf v.val
  refine ⟨hmem, fun hm ↦ ?_⟩
  unfold katoFormOperator at hm ⊢
  exact MagneticSchrodinger.formOperator_apply_eq
    (katoEmbedCLM_inj T S) (katoEmbedCLM_denseRange T S hdense) ⟨φ.toLp 2 volume, hm⟩
    (x := x₀) rfl fun v ↦ by
      change katoSesqForm T S B v x₀ = ⟪(v.val : Lp ℂ 2 (volume : Measure E)), f_H⟫_ℂ
      rw [katoSesqForm_apply]
      exact hf v.val

end CompleteKatoForm

end KatoFormConstruction

/-! ### 2. Self-Adjoint Continuum Hamiltonians in 1D and $d$D -/

section ContinuumHamiltonians

private lemma isSelfAdjoint_and_nonneg_kato_f {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι]
    (T : ι → Lp ℂ 2 (volume : Measure E) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure E))
    (hT : ∀ i, (T i).IsClosed)
    (hT_sch : ∀ i (φ : 𝓢(E, ℂ)), φ.toLp 2 volume ∈ (T i).domain)
    (f V : E → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    IsSelfAdjoint (katoFormOperator T
        (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x)))
        (dense_katoFormSubmodule_of_locallyIntegrable T hT_sch hV_loc hV_nn)
        (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)) ∧
      (katoFormOperator T
        (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x)))
        (dense_katoFormSubmodule_of_locallyIntegrable T hT_sch hV_loc hV_nn)
        (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)).IsNonnegative :=
  isSelfAdjoint_and_nonneg_katoFormOperator T hT
    (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x)))
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        hV_loc.aestronglyMeasurable.aemeasurable)).isClosed
    (dense_katoFormSubmodule_of_locallyIntegrable T hT_sch hV_loc hV_nn)
    (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)
    (isSelfAdjoint_l2BoundedRealMul volume f hf_meas ha.le hfa hfb) ha
    fun w ↦ (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb w).1

/-- Every Schwartz function belongs to the domain of `mulRealLp volume (fun x ↦ √(V x))` when
`V` is nonnegative and has temperate growth. -/
lemma schwartz_mem_sqrt_V_domain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x) (φ : 𝓢(E, ℂ)) :
    φ.toLp 2 volume ∈
      (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x))).domain := by
  rw [mem_mulRealLp_domain_iff]
  have hV_meas := hV_temp.1.continuous.measurable
  have hVc : (fun x : E ↦ (V x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  have hVφ : MemLp (fun x : E ↦ (V x : ℂ) * φ x) 2 volume :=
    ((smulLeftCLM ℂ (fun x : E ↦ (V x : ℂ)) φ).memLp 2 volume).ae_eq
      (Eventually.of_forall fun x ↦ by rw [smulLeftCLM_apply_apply hVc, smul_eq_mul])
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ((Real.sqrt (V x) : ℝ) : ℂ) * (φ.toLp 2 volume : E → ℂ) x) volume :=
    ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp
      hV_meas).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  refine ((φ.memLp 2 volume).norm.add hVφ.norm).mono' hmeas ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hVx : V x ≤ 1
  · have hs : Real.sqrt (V x) ≤ 1 := Real.sqrt_le_one.mpr hVx
    calc Real.sqrt (V x) * ‖φ x‖ ≤ 1 * ‖φ x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = ‖φ x‖ := one_mul _
      _ ≤ ‖φ x‖ + ‖(V x : ℂ) * φ x‖ := le_add_of_nonneg_right (norm_nonneg _)
  · have h1 : (1 : ℝ) < V x := lt_of_not_ge hVx
    have h0 : 0 ≤ V x := hV_nn x
    have hs : Real.sqrt (V x) ≤ V x := by
      calc Real.sqrt (V x) = Real.sqrt (V x * 1) := by rw [mul_one]
        _ ≤ Real.sqrt (V x * V x) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1.le h0)
        _ = V x := Real.sqrt_mul_self h0
    calc Real.sqrt (V x) * ‖φ x‖ ≤ V x * ‖φ x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = ‖(V x : ℂ) * φ x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ ‖φ x‖ + ‖(V x : ℂ) * φ x‖ := le_add_of_nonneg_left (norm_nonneg _)

private lemma inner_sqrt_V_schwartz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    (u : (MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x))).domain)
    (φ : 𝓢(E, ℂ)) :
    ⟪MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x)) u,
        MeasureTheory.mulRealLp (volume : Measure E) (fun x ↦ Real.sqrt (V x))
          ⟨φ.toLp 2 volume, schwartz_mem_sqrt_V_domain hV_temp hV_nn φ⟩⟫_ℂ =
      ⟪(u : Lp ℂ 2 volume), (smulLeftCLM ℂ (fun x : E ↦ (V x : ℂ)) φ).toLp 2 volume⟫_ℂ := by
  have hVc : (fun x : E ↦ (V x : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hV_temp
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulRealLp_apply volume (fun x ↦ Real.sqrt (V x)) u,
    coeFn_mulRealLp_apply volume (fun x ↦ Real.sqrt (V x))
      ⟨φ.toLp 2 volume, schwartz_mem_sqrt_V_domain hV_temp hV_nn φ⟩,
    φ.coeFn_toLp 2 volume,
    (smulLeftCLM ℂ (fun x : E ↦ (V x : ℂ)) φ).coeFn_toLp 2 volume] with x hu hφ hx hVφ
  change ⟪(MeasureTheory.mulRealLp volume (fun x ↦ √(V x)) u : E → ℂ) x,
      (MeasureTheory.mulRealLp volume (fun x ↦ √(V x))
        ⟨φ.toLp 2 volume, schwartz_mem_sqrt_V_domain hV_temp hV_nn φ⟩ : E → ℂ) x⟫_ℂ =
    ⟪(u : E → ℂ) x,
      ((smulLeftCLM ℂ (fun x : E ↦ (V x : ℂ)) φ).toLp 2 volume : E → ℂ) x⟫_ℂ
  rw [hu, hφ, hx, hVφ, smulLeftCLM_apply_apply hVc, smul_eq_mul,
    RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, starRingEnd_apply]
  have hr : star (Real.sqrt (V x) : ℂ) = (Real.sqrt (V x) : ℂ) := Complex.conj_ofReal _
  rw [hr]
  calc (↑(Real.sqrt (V x)) * φ x) * (↑(Real.sqrt (V x)) * star ((u : E → ℂ) x))
      = (↑(Real.sqrt (V x)) * ↑(Real.sqrt (V x))) * (φ x * star ((u : E → ℂ) x)) := by ring
    _ = ↑(V x) * (φ x * star ((u : E → ℂ) x)) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hV_nn x)]
    _ = (↑(V x) * φ x) * star ((u : E → ℂ) x) := by ring

private lemma clm_pow_apply {E' : Type*} [TopologicalSpace E'] [AddCommMonoid E'] [Module ℂ E']
    (T : E' →L[ℂ] E') : ∀ (k : ℕ) (x : E'), (T ^ k) x = (T^[k]) x
  | 0, _ => rfl
  | k + 1, x => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        clm_pow_apply T k x, Function.iterate_succ_apply']

/-- 1D continuum Hamiltonian `H = p^α f(x) p^α + V(x)` on `Lp ℂ 2 (volume : Measure ℝ)`
for nonnegative locally integrable `V` (`0 ≤ V`), defined via the Kato representation of the
closed form `q(u, v) = ⟪p^α u, f · p^α v⟫ + ⟪V^{1/2} u, V^{1/2} v⟫`. -/
def continuumHamiltonian1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  katoFormOperator (fun _ : Unit ↦ momPow1D α)
    (MeasureTheory.mulRealLp (volume : Measure ℝ) (fun x ↦ Real.sqrt (V x)))
    (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ momPow1D α)
      (fun _ ↦ schwartz_mem_momPow1D_domain α) hV_loc hV_nn)
    (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)

/-- Definitional unfolding of `continuumHamiltonian1D`. -/
theorem continuumHamiltonian1D_def (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb =
      katoFormOperator (fun _ : Unit ↦ momPow1D α)
        (MeasureTheory.mulRealLp (volume : Measure ℝ) (fun x ↦ Real.sqrt (V x)))
        (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ momPow1D α)
          (fun _ ↦ schwartz_mem_momPow1D_domain α) hV_loc hV_nn)
        (l2BoundedRealMul volume f hf_meas ha.le hfa hfb) := by rfl

/-- `continuumHamiltonian1D` is self-adjoint on `L²(ℝ)`. -/
theorem isSelfAdjoint_continuumHamiltonian1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    IsSelfAdjoint (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb) :=
  (isSelfAdjoint_and_nonneg_kato_f (fun _ : Unit ↦ momPow1D α)
    (fun _ ↦ isClosed_momPow1D α) (fun _ ↦ schwartz_mem_momPow1D_domain α)
    f V hf_meas hV_loc hV_nn ha hfa hfb).1

/-- `continuumHamiltonian1D` is nonnegative on `L²(ℝ)`. -/
theorem isNonnegative_continuumHamiltonian1D (α : ℕ) (f V : ℝ → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb).IsNonnegative :=
  (isSelfAdjoint_and_nonneg_kato_f (fun _ : Unit ↦ momPow1D α)
    (fun _ ↦ isClosed_momPow1D α) (fun _ ↦ schwartz_mem_momPow1D_domain α)
    f V hf_meas hV_loc hV_nn ha hfa hfb).2

/-- Every vector in `dom(continuumHamiltonian1D)` lies in `dom(momPow1D α)`. -/
theorem domain_continuumHamiltonian1D_le_momPow1D {α : ℕ} {f V : ℝ → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (momPow1D α).domain := fun _ hu ↦
  mem_kato_T (domain_katoFormOperator_le (fun _ : Unit ↦ momPow1D α) _ _ _ hu) ()

/-- Every vector in `dom(continuumHamiltonian1D)` lies in `dom(mulRealLp volume (√V))`. -/
theorem domain_continuumHamiltonian1D_le_sqrt_V {α : ℕ} {f V : ℝ → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (MeasureTheory.mulRealLp (volume : Measure ℝ) (fun x ↦ Real.sqrt (V x))).domain :=
  fun _ hu ↦ (domain_katoFormOperator_le (fun _ : Unit ↦ momPow1D α) _ _ _ hu).2

/-- Energy-form identity for `continuumHamiltonian1D`. -/
theorem inner_continuumHamiltonian1D {α : ℕ} {f V : ℝ → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u v : (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    ⟪(u : Lp ℂ 2 (volume : Measure ℝ)),
        continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb v⟫_ℂ =
      ⟪momPow1D α ⟨(u : _), domain_continuumHamiltonian1D_le_momPow1D u.2⟩,
          l2BoundedRealMul volume f hf_meas ha.le hfa hfb
            (momPow1D α ⟨(v : _), domain_continuumHamiltonian1D_le_momPow1D v.2⟩)⟫_ℂ +
        ⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(u : _), domain_continuumHamiltonian1D_le_sqrt_V u.2⟩,
          MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(v : _), domain_continuumHamiltonian1D_le_sqrt_V v.2⟩⟫_ℂ := by
  simpa [continuumHamiltonian1D] using
    inner_katoFormOperator_eq (fun _ : Unit ↦ momPow1D α) _ _ _ u v

/-- Kinetic lower bound `a ‖p^α u‖² ≤ Re ⟪u, H u⟫` for `continuumHamiltonian1D`. -/
theorem kinetic_le_continuumHamiltonian1D {α : ℕ} {f V : ℝ → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u : (continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    a * ‖momPow1D α ⟨(u : _), domain_continuumHamiltonian1D_le_momPow1D u.2⟩‖ ^ 2 ≤
      (⟪(u : Lp ℂ 2 (volume : Measure ℝ)),
        continuumHamiltonian1D α f V hf_meas hV_loc hV_nn ha hfa hfb u⟫_ℂ).re := by
  rw [inner_continuumHamiltonian1D u u, Complex.add_re]
  have h1 := (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb
    (momPow1D α ⟨(u : _), domain_continuumHamiltonian1D_le_momPow1D u.2⟩)).1
  have h2 := re_inner_self_nonneg (MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
    ⟨(u : _), domain_continuumHamiltonian1D_le_sqrt_V u.2⟩)
  linarith

private lemma inner_momPow1D_schwartz {α : ℕ} (u : (momPow1D α).domain) (ψ : 𝓢(ℝ, ℂ)) :
    ⟪momPow1D α u, ψ.toLp 2 volume⟫_ℂ =
      ⟪(u : Lp ℂ 2 volume), ((schwartzMom1D^[α]) ψ).toLp 2 volume⟫_ℂ := by
  have h1 := (isSelfAdjoint_momPow1D α).isFormalAdjoint u
    ⟨ψ.toLp 2 volume, schwartz_mem_momPow1D_domain α ψ⟩
  rwa [momPow1D_schwartz_apply] at h1

/-- Classical 1D Hamiltonian action on `𝓢(ℝ, ℂ)`:
`H φ = p^α (f · p^α φ) + V · φ`. -/
def schwartzHam1D (α : ℕ) (f V : ℝ → ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (schwartzMom1D ^ α).comp
    ((smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ))).comp (schwartzMom1D ^ α)) +
    smulLeftCLM ℂ (fun x : ℝ ↦ (V x : ℂ))

@[simp, grind =]
theorem schwartzHam1D_apply (α : ℕ) (f V : ℝ → ℝ) (φ : 𝓢(ℝ, ℂ)) :
    schwartzHam1D α f V φ =
      (schwartzMom1D^[α]) (smulLeftCLM ℂ (fun x : ℝ ↦ (f x : ℂ)) ((schwartzMom1D^[α]) φ)) +
        smulLeftCLM ℂ (fun x : ℝ ↦ (V x : ℂ)) φ := by
  simp only [schwartzHam1D, add_apply, ContinuousLinearMap.comp_apply, clm_pow_apply]

private lemma continuumHamiltonian1D_schwartz_aux {α : ℕ} {f V : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ : 𝓢(ℝ, ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonian1D α f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain ∧
      ∀ hmem, continuumHamiltonian1D α f V
          hf_temp.1.continuous.measurable.aemeasurable
          hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
          ⟨φ.toLp 2 volume, hmem⟩ = (schwartzHam1D α f V φ).toLp 2 volume := by
  refine schwartz_mem_katoFormOperator_domain (fun _ : Unit ↦ momPow1D α) _
    (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ momPow1D α)
      (fun _ ↦ schwartz_mem_momPow1D_domain α) hV_temp.1.continuous.locallyIntegrable hV_nn)
    (l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb) φ
    (fun _ ↦ schwartz_mem_momPow1D_domain α φ) (schwartz_mem_sqrt_V_domain hV_temp hV_nn φ)
    ((schwartzHam1D α f V φ).toLp 2 volume) fun u ↦ ?_
  rw [Finset.univ_unique, Finset.sum_singleton, momPow1D_schwartz_apply,
    l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
    inner_momPow1D_schwartz, inner_sqrt_V_schwartz hV_temp hV_nn, ← inner_add_right,
    ← toLpCLM_apply (𝕜 := ℂ), ← toLpCLM_apply (𝕜 := ℂ), ← map_add, toLpCLM_apply,
    schwartzHam1D_apply]

/-- Every Schwartz function belongs to `dom(continuumHamiltonian1D)` when `f, V` have temperate
growth and `V ≥ 0`. -/
theorem schwartz_mem_continuumHamiltonian1D_domain {α : ℕ} {f V : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ : 𝓢(ℝ, ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonian1D α f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain :=
  (continuumHamiltonian1D_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).1

/-- Classical action of `continuumHamiltonian1D` on a Schwartz function `φ : 𝓢(ℝ, ℂ)`. -/
theorem continuumHamiltonian1D_schwartz_apply {α : ℕ} {f V : ℝ → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (φ : 𝓢(ℝ, ℂ)) :
    continuumHamiltonian1D α f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
        ⟨φ.toLp 2 volume,
          schwartz_mem_continuumHamiltonian1D_domain hf_temp hV_temp hV_nn ha hfa hfb φ⟩ =
      (schwartzHam1D α f V φ).toLp 2 volume :=
  (continuumHamiltonian1D_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).2 _

/-! #### $d$-dimensional even-$\alpha$ continuum Hamiltonian -/

/-- $d$-dimensional even-$\alpha$ continuum Hamiltonian `H = p^α f(x) p^α + V(x)` on
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))` for nonnegative locally integrable
`V` (`0 ≤ V`). -/
def continuumHamiltonianEven (d α : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  katoFormOperator (fun _ : Unit ↦ totMomPowOp d α)
    (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ Real.sqrt (V x)))
    (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ totMomPowOp d α)
      (fun _ ↦ schwartz_mem_totMomPowOp_domain d α) hV_loc hV_nn)
    (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)

/-- Definitional unfolding of `continuumHamiltonianEven`. -/
theorem continuumHamiltonianEven_def (d α : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb =
      katoFormOperator (fun _ : Unit ↦ totMomPowOp d α)
        (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ Real.sqrt (V x)))
        (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ totMomPowOp d α)
          (fun _ ↦ schwartz_mem_totMomPowOp_domain d α) hV_loc hV_nn)
        (l2BoundedRealMul volume f hf_meas ha.le hfa hfb) := by rfl

/-- `continuumHamiltonianEven` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_continuumHamiltonianEven (d α : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    IsSelfAdjoint (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb) :=
  (isSelfAdjoint_and_nonneg_kato_f (fun _ : Unit ↦ totMomPowOp d α)
    (fun _ ↦ isClosed_totMomPowOp d α) (fun _ ↦ schwartz_mem_totMomPowOp_domain d α)
    f V hf_meas hV_loc hV_nn ha hfa hfb).1

/-- `continuumHamiltonianEven` is nonnegative on `L²(ℝ^d)`. -/
theorem isNonnegative_continuumHamiltonianEven (d α : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb).IsNonnegative :=
  (isSelfAdjoint_and_nonneg_kato_f (fun _ : Unit ↦ totMomPowOp d α)
    (fun _ ↦ isClosed_totMomPowOp d α) (fun _ ↦ schwartz_mem_totMomPowOp_domain d α)
    f V hf_meas hV_loc hV_nn ha hfa hfb).2

/-- Domain inclusion `dom(continuumHamiltonianEven) ≤ dom(totMomPowOp d α)`. -/
theorem domain_continuumHamiltonianEven_le_totMomPowOp {d α : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (totMomPowOp d α).domain := fun _ hu ↦
  mem_kato_T (domain_katoFormOperator_le (fun _ : Unit ↦ totMomPowOp d α) _ _ _ hu) ()

/-- Domain inclusion `dom(continuumHamiltonianEven) ≤ dom(mulRealLp volume (√V))`. -/
theorem domain_continuumHamiltonianEven_le_sqrt_V {d α : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ Real.sqrt (V x))).domain :=
  fun _ hu ↦ (domain_katoFormOperator_le (fun _ : Unit ↦ totMomPowOp d α) _ _ _ hu).2

/-- Energy-form identity for `continuumHamiltonianEven`. -/
theorem inner_continuumHamiltonianEven {d α : ℕ} {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u v : (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    ⟪(u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb v⟫_ℂ =
      ⟪totMomPowOp d α ⟨(u : _), domain_continuumHamiltonianEven_le_totMomPowOp u.2⟩,
          l2BoundedRealMul volume f hf_meas ha.le hfa hfb
            (totMomPowOp d α ⟨(v : _), domain_continuumHamiltonianEven_le_totMomPowOp v.2⟩)⟫_ℂ +
        ⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(u : _), domain_continuumHamiltonianEven_le_sqrt_V u.2⟩,
          MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(v : _), domain_continuumHamiltonianEven_le_sqrt_V v.2⟩⟫_ℂ := by
  simpa [continuumHamiltonianEven] using
    inner_katoFormOperator_eq (fun _ : Unit ↦ totMomPowOp d α) _ _ _ u v

/-- Kinetic lower bound `a ‖p^α u‖² ≤ Re ⟪u, H u⟫` for `continuumHamiltonianEven`. -/
theorem kinetic_le_continuumHamiltonianEven {d α : ℕ} {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u : (continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    a * ‖totMomPowOp d α ⟨(u : _), domain_continuumHamiltonianEven_le_totMomPowOp u.2⟩‖ ^ 2 ≤
      (⟪(u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        continuumHamiltonianEven d α f V hf_meas hV_loc hV_nn ha hfa hfb u⟫_ℂ).re := by
  rw [inner_continuumHamiltonianEven u u, Complex.add_re]
  have h1 := (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb
    (totMomPowOp d α ⟨(u : _), domain_continuumHamiltonianEven_le_totMomPowOp u.2⟩)).1
  have h2 := re_inner_self_nonneg (MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
    ⟨(u : _), domain_continuumHamiltonianEven_le_sqrt_V u.2⟩)
  linarith

private lemma inner_totMomPowOp_even_schwartz {d k : ℕ}
    (u : (totMomPowOp d (2 * k)).domain) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪totMomPowOp d (2 * k) u, ψ.toLp 2 volume⟫_ℂ =
      ⟪(u : Lp ℂ 2 volume), (((schwartzMomSq d)^[k]) ψ).toLp 2 volume⟫_ℂ := by
  have h1 := (isSelfAdjoint_totMomPowOp d (2 * k)).isFormalAdjoint u
    ⟨ψ.toLp 2 volume, schwartz_mem_totMomPowOp_domain d (2 * k) ψ⟩
  rwa [totMomPowOp_even_schwartz_apply] at h1

/-- Classical even-order $d$D Hamiltonian action on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`:
`H φ = (p²)^k (f · (p²)^k φ) + V · φ` for `α = 2 k`. -/
def schwartzHamEven (d k : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((schwartzMomSq d) ^ k).comp
    ((smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))).comp
      ((schwartzMomSq d) ^ k)) +
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ))

@[simp, grind =]
theorem schwartzHamEven_apply (d k : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzHamEven d k f V φ =
      ((schwartzMomSq d)^[k]) (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
        (((schwartzMomSq d)^[k]) φ)) +
      smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ)) φ := by
  simp only [schwartzHamEven, add_apply, ContinuousLinearMap.comp_apply, clm_pow_apply]

private lemma continuumHamiltonianEven_schwartz_aux {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonianEven d (2 * k) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain ∧
      ∀ hmem, continuumHamiltonianEven d (2 * k) f V
          hf_temp.1.continuous.measurable.aemeasurable
          hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
          ⟨φ.toLp 2 volume, hmem⟩ = (schwartzHamEven d k f V φ).toLp 2 volume := by
  refine schwartz_mem_katoFormOperator_domain (fun _ : Unit ↦ totMomPowOp d (2 * k)) _
    (dense_katoFormSubmodule_of_locallyIntegrable (fun _ : Unit ↦ totMomPowOp d (2 * k))
      (fun _ ↦ schwartz_mem_totMomPowOp_domain d (2 * k))
      hV_temp.1.continuous.locallyIntegrable hV_nn)
    (l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb) φ
    (fun _ ↦ schwartz_mem_totMomPowOp_domain d (2 * k) φ)
    (schwartz_mem_sqrt_V_domain hV_temp hV_nn φ)
    ((schwartzHamEven d k f V φ).toLp 2 volume) fun u ↦ ?_
  rw [Finset.univ_unique, Finset.sum_singleton, totMomPowOp_even_schwartz_apply,
    l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
    inner_totMomPowOp_even_schwartz, inner_sqrt_V_schwartz hV_temp hV_nn, ← inner_add_right,
    ← toLpCLM_apply (𝕜 := ℂ), ← toLpCLM_apply (𝕜 := ℂ), ← map_add, toLpCLM_apply,
    schwartzHamEven_apply]

/-- Every Schwartz function belongs to `dom(continuumHamiltonianEven d (2 * k))` when `f, V`
have temperate growth and `V ≥ 0`. -/
theorem schwartz_mem_continuumHamiltonianEven_domain {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonianEven d (2 * k) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain :=
  (continuumHamiltonianEven_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).1

/-- Classical action of `continuumHamiltonianEven d (2 * k)` on Schwartz space. -/
theorem continuumHamiltonianEven_schwartz_apply {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    continuumHamiltonianEven d (2 * k) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
        ⟨φ.toLp 2 volume,
          schwartz_mem_continuumHamiltonianEven_domain hf_temp hV_temp hV_nn ha hfa hfb φ⟩ =
      (schwartzHamEven d k f V φ).toLp 2 volume :=
  (continuumHamiltonianEven_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).2 _

/-! #### $d$-dimensional odd-$\alpha$ continuum Hamiltonian -/

/-- $d$-dimensional odd-$\alpha$ continuum Hamiltonian
`H = ∑_{j=1}^d p^{α-1} p_j f(x) p_j p^{α-1} + V(x)` on `L²(ℝ^d)` for `1 ≤ α` and nonnegative
locally integrable `V` (`0 ≤ V`). -/
def continuumHamiltonianOdd (d α : ℕ) (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  katoFormOperator (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
    (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ Real.sqrt (V x)))
    (dense_katoFormSubmodule_of_locallyIntegrable (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
      (fun j φ ↦ mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j
        ((Nat.sub_add_cancel hα).symm ▸ schwartz_mem_totMomPowOp_domain d α φ))
      hV_loc hV_nn)
    (l2BoundedRealMul volume f hf_meas ha.le hfa hfb)

/-- Definitional unfolding of `continuumHamiltonianOdd`. -/
theorem continuumHamiltonianOdd_def (d α : ℕ) (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb =
      katoFormOperator (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
        (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ Real.sqrt (V x)))
        (dense_katoFormSubmodule_of_locallyIntegrable
          (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
          (fun j φ ↦ mem_momCoordTotPowOp_domain_of_mem_totMomPowOp_succ j
            ((Nat.sub_add_cancel hα).symm ▸ schwartz_mem_totMomPowOp_domain d α φ))
          hV_loc hV_nn)
        (l2BoundedRealMul volume f hf_meas ha.le hfa hfb) := by rfl

/-- `continuumHamiltonianOdd` is self-adjoint on `L²(ℝ^d)`. -/
theorem isSelfAdjoint_continuumHamiltonianOdd (d α : ℕ) (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    IsSelfAdjoint (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb) :=
  (isSelfAdjoint_and_nonneg_kato_f (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
    (fun j ↦ isClosed_momCoordTotPowOp d j (α - 1))
    (fun j ↦ schwartz_mem_momCoordTotPowOp_domain d j (α - 1))
    f V hf_meas hV_loc hV_nn ha hfa hfb).1

/-- `continuumHamiltonianOdd` is nonnegative on `L²(ℝ^d)`. -/
theorem isNonnegative_continuumHamiltonianOdd (d α : ℕ) (hα : 1 ≤ α)
    (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_meas : AEMeasurable f volume) (hV_loc : LocallyIntegrable V volume)
    (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) :
    (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).IsNonnegative :=
  (isSelfAdjoint_and_nonneg_kato_f (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1))
    (fun j ↦ isClosed_momCoordTotPowOp d j (α - 1))
    (fun j ↦ schwartz_mem_momCoordTotPowOp_domain d j (α - 1))
    f V hf_meas hV_loc hV_nn ha hfa hfb).2

/-- Domain inclusion `dom(continuumHamiltonianOdd) ≤ dom(momCoordTotPowOp d j (α - 1))`. -/
theorem domain_continuumHamiltonianOdd_le_momCoordTotPowOp {d α : ℕ} {hα : 1 ≤ α}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} (j : Fin d) :
    (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (momCoordTotPowOp d j (α - 1)).domain := fun _ hu ↦
  mem_kato_T (domain_katoFormOperator_le _ _ _ _ hu) j

/-- Domain inclusion `dom(continuumHamiltonianOdd) ≤ dom(mulRealLp volume (√V))`. -/
theorem domain_continuumHamiltonianOdd_le_sqrt_V {d α : ℕ} {hα : 1 ≤ α}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (MeasureTheory.mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ Real.sqrt (V x))).domain :=
  fun _ hu ↦ (domain_katoFormOperator_le _ _ _ _ hu).2

/-- For `1 ≤ α`, every vector in `dom(continuumHamiltonianOdd d α)` also lies in
`dom(totMomPowOp d α)`. -/
theorem domain_continuumHamiltonianOdd_le_totMomPowOp {d α : ℕ} (hα : 1 ≤ α)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b} :
    (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).domain ≤
      (totMomPowOp d α).domain := fun _ hu ↦ by
  have heq : α - 1 + 1 = α := Nat.sub_add_cancel hα
  rw [← heq]
  exact mem_totMomPowOp_succ_of_forall_mem_momCoordTotPowOp fun j ↦
    domain_continuumHamiltonianOdd_le_momCoordTotPowOp j hu

/-- Energy-form identity for `continuumHamiltonianOdd`. -/
theorem inner_continuumHamiltonianOdd {d α : ℕ} {hα : 1 ≤ α}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u v : (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    ⟪(u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb v⟫_ℂ =
      (∑ j : Fin d, ⟪momCoordTotPowOp d j (α - 1)
          ⟨(u : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j u.2⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb
          (momCoordTotPowOp d j (α - 1)
            ⟨(v : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j v.2⟩)⟫_ℂ) +
        ⟪MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(u : _), domain_continuumHamiltonianOdd_le_sqrt_V u.2⟩,
          MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
            ⟨(v : _), domain_continuumHamiltonianOdd_le_sqrt_V v.2⟩⟫_ℂ := by
  simpa [continuumHamiltonianOdd] using inner_katoFormOperator_eq
    (fun j : Fin d ↦ momCoordTotPowOp d j (α - 1)) _ _ _ u v

private lemma norm_totMomPowOp_eq_of_nat_eq {d m n : ℕ} (h : m = n)
    {u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hm : u ∈ (totMomPowOp d m).domain) (hn : u ∈ (totMomPowOp d n).domain) :
    ‖totMomPowOp d m ⟨u, hm⟩‖ = ‖totMomPowOp d n ⟨u, hn⟩‖ := by
  subst h; rfl

/-- Kinetic lower bound `a ‖p^α u‖² ≤ Re ⟪u, H u⟫` for `continuumHamiltonianOdd`. -/
theorem kinetic_le_continuumHamiltonianOdd {d α : ℕ} (hα : 1 ≤ α)
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    {hf_meas : AEMeasurable f volume} {hV_loc : LocallyIntegrable V volume}
    {hV_nn : ∀ x, 0 ≤ V x}
    {a b : ℝ} {ha : 0 < a} {hfa : ∀ x, a ≤ f x} {hfb : ∀ x, f x ≤ b}
    (u : (continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb).domain) :
    a * ‖totMomPowOp d α ⟨(u : _), domain_continuumHamiltonianOdd_le_totMomPowOp hα u.2⟩‖ ^ 2 ≤
      (⟪(u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        continuumHamiltonianOdd d α hα f V hf_meas hV_loc hV_nn ha hfa hfb u⟫_ℂ).re := by
  rw [inner_continuumHamiltonianOdd u u, Complex.add_re, Complex.re_sum]
  have h1 : a * ∑ j : Fin d, ‖momCoordTotPowOp d j (α - 1)
      ⟨(u : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j u.2⟩‖ ^ 2 ≤
      ∑ j : Fin d, (⟪momCoordTotPowOp d j (α - 1)
          ⟨(u : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j u.2⟩,
        l2BoundedRealMul volume f hf_meas ha.le hfa hfb
           (momCoordTotPowOp d j (α - 1)
            ⟨(u : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j u.2⟩)⟫_ℂ).re := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      (re_inner_l2BoundedRealMul_bounds volume f hf_meas ha.le hfa hfb _).1
  have hsum : ∑ j : Fin d, ‖momCoordTotPowOp d j (α - 1)
      ⟨(u : _), domain_continuumHamiltonianOdd_le_momCoordTotPowOp j u.2⟩‖ ^ 2 =
      ‖totMomPowOp d α ⟨(u : _), domain_continuumHamiltonianOdd_le_totMomPowOp hα u.2⟩‖ ^ 2 := by
    have heq : α - 1 + 1 = α := Nat.sub_add_cancel hα
    have hdom : (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∈
        (totMomPowOp d (α - 1 + 1)).domain := by
      rw [heq]; exact domain_continuumHamiltonianOdd_le_totMomPowOp hα u.2
    have hdec := sum_norm_sq_momCoordTotPowOp_eq hdom
    rw [norm_totMomPowOp_eq_of_nat_eq heq hdom] at hdec
    exact hdec
  have h2 := re_inner_self_nonneg (MeasureTheory.mulRealLp volume (fun x ↦ Real.sqrt (V x))
    ⟨(u : _), domain_continuumHamiltonianOdd_le_sqrt_V u.2⟩)
  rw [hsum] at h1
  linarith

private lemma inner_momCoordTotPowOp_even_schwartz {d k : ℕ} (j : Fin d)
    (u : (momCoordTotPowOp d j (2 * k)).domain) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⟪momCoordTotPowOp d j (2 * k) u, ψ.toLp 2 volume⟫_ℂ =
      ⟪(u : Lp ℂ 2 volume),
        (schwartzMomCoord d j (((schwartzMomSq d)^[k]) ψ)).toLp 2 volume⟫_ℂ := by
  have h1 := (isSelfAdjoint_momCoordTotPowOp d j (2 * k)).isFormalAdjoint u
    ⟨ψ.toLp 2 volume, schwartz_mem_momCoordTotPowOp_domain d j (2 * k) ψ⟩
  rwa [momCoordTotPowOp_even_schwartz_apply] at h1

/-- Classical odd-order $d$D Hamiltonian action on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)` for
`α = 2 k + 1`: `H φ = (p²)^k (∑_j p_j (f · p_j ((p²)^k φ))) + V · φ`. -/
def schwartzHamOdd (d k : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((schwartzMomSq d) ^ k).comp
    (∑ j : Fin d, (schwartzMomCoord d j).comp
      ((smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))).comp
        ((schwartzMomCoord d j).comp ((schwartzMomSq d) ^ k)))) +
    smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ))

@[simp, grind =]
theorem schwartzHamOdd_apply (d k : ℕ) (f V : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzHamOdd d k f V φ =
      ((schwartzMomSq d)^[k]) (∑ j : Fin d, schwartzMomCoord d j
        (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
          (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ)))) +
      smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (V x : ℂ)) φ := by
  simp only [schwartzHamOdd, add_apply, ContinuousLinearMap.comp_apply, sum_apply, clm_pow_apply]

private lemma continuumHamiltonianOdd_schwartz_aux {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonianOdd d (2 * k + 1) (by omega) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain ∧
      ∀ hmem, continuumHamiltonianOdd d (2 * k + 1) (by omega) f V
          hf_temp.1.continuous.measurable.aemeasurable
          hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
          ⟨φ.toLp 2 volume, hmem⟩ = (schwartzHamOdd d k f V φ).toLp 2 volume := by
  refine schwartz_mem_katoFormOperator_domain (fun j : Fin d ↦ momCoordTotPowOp d j (2 * k)) _
    (dense_katoFormSubmodule_of_locallyIntegrable (fun j : Fin d ↦ momCoordTotPowOp d j (2 * k))
      (fun j ↦ schwartz_mem_momCoordTotPowOp_domain d j (2 * k))
      hV_temp.1.continuous.locallyIntegrable hV_nn)
    (l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb)
    φ (fun j ↦ schwartz_mem_momCoordTotPowOp_domain d j (2 * k) φ)
    (schwartz_mem_sqrt_V_domain hV_temp hV_nn φ)
    ((schwartzHamOdd d k f V φ).toLp 2 volume) fun u ↦ ?_
  have hsum : ∑ j : Fin d, ⟪momCoordTotPowOp d j (2 * k) ⟨(u : _), mem_kato_T u.2 j⟩,
      l2BoundedRealMul volume f hf_temp.1.continuous.measurable.aemeasurable ha.le hfa hfb
        (momCoordTotPowOp d j (2 * k)
          ⟨φ.toLp 2 volume, schwartz_mem_momCoordTotPowOp_domain d j (2 * k) φ⟩)⟫_ℂ =
      ⟪(u : Lp ℂ 2 volume),
        (((schwartzMomSq d)^[k]) (∑ j : Fin d, schwartzMomCoord d j
          (smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ))
            (schwartzMomCoord d j (((schwartzMomSq d)^[k]) φ))))).toLp 2 volume⟫_ℂ := by
    simp_rw [momCoordTotPowOp_even_schwartz_apply,
      l2BoundedRealMul_schwartz_apply hf_temp ha.le hfa hfb,
      inner_momCoordTotPowOp_even_schwartz, schwartzMomCoord_iterate_schwartzMomSq_comm]
    rw [← inner_sum]
    congr 1
    simp_rw [← clm_pow_apply (schwartzMomSq d) k, ← toLpCLM_apply (𝕜 := ℂ) (μ := volume)]
    rw [← map_sum, ← map_sum]
  rw [hsum, inner_sqrt_V_schwartz hV_temp hV_nn, ← inner_add_right,
    ← toLpCLM_apply (𝕜 := ℂ), ← toLpCLM_apply (𝕜 := ℂ), ← map_add, toLpCLM_apply,
    schwartzHamOdd_apply]

/-- Every Schwartz function belongs to `dom(continuumHamiltonianOdd d (2 * k + 1))` when `f, V`
have temperate growth and `V ≥ 0`. -/
theorem schwartz_mem_continuumHamiltonianOdd_domain {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    φ.toLp 2 volume ∈
      (continuumHamiltonianOdd d (2 * k + 1) (by omega) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb).domain :=
  (continuumHamiltonianOdd_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).1

/-- Classical action of `continuumHamiltonianOdd d (2 * k + 1)` on Schwartz space. -/
theorem continuumHamiltonianOdd_schwartz_apply {d k : ℕ}
    {f V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_temp : f.HasTemperateGrowth) (hV_temp : V.HasTemperateGrowth) (hV_nn : ∀ x, 0 ≤ V x)
    {a b : ℝ} (ha : 0 < a) (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    continuumHamiltonianOdd d (2 * k + 1) (by omega) f V
        hf_temp.1.continuous.measurable.aemeasurable
        hV_temp.1.continuous.locallyIntegrable hV_nn ha hfa hfb
        ⟨φ.toLp 2 volume,
          schwartz_mem_continuumHamiltonianOdd_domain hf_temp hV_temp hV_nn ha hfa hfb φ⟩ =
      (schwartzHamOdd d k f V φ).toLp 2 volume :=
  (continuumHamiltonianOdd_schwartz_aux hf_temp hV_temp hV_nn ha hfa hfb φ).2 _

end ContinuumHamiltonians

end Papers.arxiv_2310_02856

end
