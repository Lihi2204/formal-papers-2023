module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Azouzi, Marwa Masmoudi, "Some
   characterizations of ergodicity in Riesz spaces", arXiv:2312.12454,
   https://arxiv.org/abs/2312.12454. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.Riesz.CondExp

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Expectation Preserving Systems and Preliminaries

This module formalizes Section 2 of Azouzi and Masmoudi (`arXiv:2312.12454`), developing the
operator-theoretic framework of conditional expectation preserving systems `(E, T, S, e)` on
Dedekind complete Riesz spaces:

1. **Conditional expectation preserving systems (`CondExpPreservingSystem`)**: a conditional Riesz
   triple `(E, e, T)` paired with an order-continuous Riesz homomorphism `S : E →ₗ[ℝ] E`
   satisfying `S e = e` and `T ∘ S = T`, together with Cesàro averages `cesaroMean` and the
   fixed-point subspace `invariantSet`.
2. **Ergodicity (`CondExpPreservingSystem.IsErgodic`)**: `S f = f → T f = f` for all `f : E`, and
   its equivalence with invariance on fragments of `e` (`isErgodic_iff_forall_isFragment`).
3. **Commutation on the range (`op_eq_self_of_mem_range`)**: `S f = f` for all `f ∈ Set.range T`
   (`S ∘ T = T`).
4. **Fragment preservation (`map_eq_self_of_isFragment_map`)**: if `p` and `T p` are both fragments
   of `e`, then `T p = p`.
5. **Non-vacuity witness (`fin2SwapSystem`)**: the two-coordinate averaging expectation `avgFin2`
   with the coordinate swap `swapFin2` on `Fin 2 → ℝ`, proved to be an ergodic conditional
   expectation preserving system.

## Main declarations

* `Papers.arxiv_2312_12454.CondExpPreservingSystem`,
  `Papers.arxiv_2312_12454.cesaroMean`, `Papers.arxiv_2312_12454.invariantSet`
* `Papers.arxiv_2312_12454.CondExpPreservingSystem.IsErgodic`,
  `Papers.arxiv_2312_12454.CondExpPreservingSystem.isErgodic_def`,
  `Papers.arxiv_2312_12454.CondExpPreservingSystem.isErgodic_iff`
* `Papers.arxiv_2312_12454.CondExpPreservingSystem.isErgodic_iff_forall_isFragment`
* `Papers.arxiv_2312_12454.CondExpPreservingSystem.op_eq_self_of_mem_range`,
  `Papers.arxiv_2312_12454.CondExpPreservingSystem.op_map`
* `Papers.arxiv_2312_12454.map_eq_self_of_isFragment_map`
* `Papers.arxiv_2312_12454.swapFin2`, `Papers.arxiv_2312_12454.fin2SwapSystem`,
  `Papers.arxiv_2312_12454.fin2SwapSystem_isErgodic`,
  `Papers.arxiv_2312_12454.fin2IdSystem`, `Papers.arxiv_2312_12454.fin2IdSystem_not_isErgodic`

## Source correspondence

* Definition 1 (Section 2 of `arXiv:2312.12454`): `CondExpPreservingSystem.IsErgodic`,
  `CondExpPreservingSystem.isErgodic_def`, `CondExpPreservingSystem.isErgodic_iff`.
* `\label{LC}` (Lemma 2, Section 2 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.isErgodic_iff_forall_isFragment`.
* `\label{ST}` (Lemma 3, Section 2 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.op_eq_self_of_mem_range`, `CondExpPreservingSystem.op_map`.
* `\label{TpC}` (Lemma 4, Section 2 of `arXiv:2312.12454`): `map_eq_self_of_isFragment_map`.

## Formalization Notes

None.
-/

@[expose] public section

namespace VectorLattice
export PaperLib.VectorLattice (IsLatticeHom isLatticeHom_iff isLatticeHom_id
  IsVectorSublattice IsRegularVectorSublattice IsOrderDense isOrderDense_iff
  IsDedekindComplete isDedekindComplete_iff IsDedekindComplete.exists_isLUB
  IsDedekindComplete.exists_isGLB IsDedekindComplete.isArchimedeanLatticeGroup
  OrderTendsto orderTendsto_iff orderTendsto_const OrderTendsto.of_monotone_isLUB
  OrderTendsto.isLUB_of_monotone IsOrderContinuous isOrderContinuous_iff)
end VectorLattice

namespace PaperLib.VectorLattice.IsLatticeHom
export _root_.VectorLattice.IsLatticeHom (map_disjoint)
end PaperLib.VectorLattice.IsLatticeHom

namespace PaperLib.LinearMap.IsStrictlyPositive
export _root_.LinearMap.IsStrictlyPositive (eq_of_le_of_map_eq monotone)
end PaperLib.LinearMap.IsStrictlyPositive

namespace Papers.arxiv_2312_12454

open VectorLattice

section Helpers

private theorem isFragment_of_latticeHom {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {S : E →ₗ[ℝ] E} (hS : VectorLattice.IsLatticeHom S)
    {e p : E} (hSe : S e = e) (hp : VectorLattice.IsFragment p e) :
    VectorLattice.IsFragment (S p) e := by
  rw [VectorLattice.isFragment_iff] at hp ⊢
  have hsub : e - S p = S (e - p) := by rw [map_sub, hSe]
  rw [hsub]
  exact VectorLattice.IsLatticeHom.map_disjoint hS hp

private theorem idealPosMul_fragment_eq_inf {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e p q : E} (he : 0 ≤ e) (hp : VectorLattice.IsFragment p e)
    (hq : VectorLattice.IsFragment q e) :
    VectorLattice.idealPosMul e p q = p ⊓ q := by
  have hq0 : 0 ≤ q := (hq.nonneg_of_nonneg he).1
  rw [VectorLattice.idealPosMul_fragment_eq_principalBandProj he hp hq0,
    VectorLattice.principalBandProj_eq_inf_of_isFragment he hp hq]

private theorem orderTendsto_of_regularSublattice {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {L : Submodule ℝ E}
    [VectorLattice.IsVectorSublattice L] (hL : VectorLattice.IsRegularVectorSublattice L)
    {Γ : Type*} [Preorder Γ] {x : Γ → L} {a : L} (hx : VectorLattice.OrderTendsto x a) :
    VectorLattice.OrderTendsto (fun γ ↦ (x γ : E)) (a : E) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨Subtype.val '' S, hne.image Subtype.val,
    hdir.mono_comp fun _ _ h ↦ h, hL.isGLB hne hglb, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hbound s hs
  refine ⟨γ₀, fun γ hγ ↦ ?_⟩
  have hle : |x γ - a| ≤ s := hγ₀ γ hγ
  exact hle

end Helpers

/-! ### Section 1: Conditional Expectation Preserving Systems and Cesàro Averages -/

section SystemDefs

/-- A *conditional expectation preserving system* `(E, T, S, e)` consists of a conditional Riesz
triple `(E, e, T)` together with an order-continuous Riesz homomorphism `S : E →ₗ[ℝ] E` fixing
the weak order unit `e` (`S e = e`) and satisfying `T ∘ S = T`. -/
structure CondExpPreservingSystem (E : Type*) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    (e : E) (T : E →ₗ[ℝ] E) where
  /-- The underlying conditional Riesz triple `(E, e, T)`. -/
  triple : VectorLattice.ConditionalRieszTriple E e T
  /-- The measure-preserving Riesz homomorphism `S : E →ₗ[ℝ] E`. -/
  op : E →ₗ[ℝ] E
  /-- `op` is a vector lattice (Riesz) homomorphism. -/
  isLatticeHom_op : VectorLattice.IsLatticeHom op
  /-- `op` is order continuous. -/
  isOrderContinuous_op : VectorLattice.IsOrderContinuous op
  /-- `op` fixes the weak order unit `e` (`op e = e`). -/
  op_unit : op e = e
  /-- `op` preserves the conditional expectation (`T (op f) = T f`). -/
  comp_op : ∀ f : E, T (op f) = T f

/-- The `n`-th Cesàro mean `S_n f = n⁻¹ • ∑ k ∈ Finset.range n, (S^[k]) f` of a linear operator
`S : E →ₗ[ℝ] E`. -/
noncomputable def cesaroMean {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E →ₗ[ℝ] E) (n : ℕ) (f : E) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (S^[k]) f

lemma cesaroMean_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E →ₗ[ℝ] E) (n : ℕ) (f : E) :
    cesaroMean S n f = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (S^[k]) f := rfl

@[simp, grind =]
lemma cesaroMean_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E →ₗ[ℝ] E) (f : E) : cesaroMean S 0 f = 0 := by
  simp [cesaroMean_def]

/-- The set `ℐ_S = {f ∈ E | S f = f}` of fixed points of a linear operator `S : E →ₗ[ℝ] E`. -/
def invariantSet {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E →ₗ[ℝ] E) : Set E :=
  {f : E | S f = f}

lemma invariantSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E →ₗ[ℝ] E) :
    invariantSet S = {f : E | S f = f} := rfl

@[simp, grind =]
lemma mem_invariantSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {f : E} :
    f ∈ invariantSet S ↔ S f = f := Iff.rfl

private theorem iterate_eq_self_of_mem_invariantSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {f : E} (hf : f ∈ invariantSet S) : ∀ k : ℕ, (S^[k]) f = f
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', iterate_eq_self_of_mem_invariantSet hf k, hf]

/-- For `n ≠ 0`, every `S`-invariant element `f ∈ invariantSet S` satisfies
`cesaroMean S n f = f`. -/
theorem cesaroMean_eq_self_of_mem_invariantSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : E →ₗ[ℝ] E} {n : ℕ} (hn : n ≠ 0) {f : E} (hf : f ∈ invariantSet S) :
    cesaroMean S n f = f := by
  rw [cesaroMean_def]
  have hsum : ∑ k ∈ Finset.range n, (S^[k]) f = (n : ℝ) • f := by
    have hcongr : ∑ k ∈ Finset.range n, (S^[k]) f = ∑ _ ∈ Finset.range n, f :=
      Finset.sum_congr rfl fun k _ ↦ iterate_eq_self_of_mem_invariantSet hf k
    rw [hcongr, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

end SystemDefs

/-! ### Section 2: Ergodicity and Structural Lemmas -/

section ErgodicityAndLemmas

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- A conditional expectation preserving system `(E, T, S, e)` is *ergodic* if every
`S`-invariant element `f` (`S f = f`) is `T`-invariant (`T f = f`). -/
def CondExpPreservingSystem.IsErgodic {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) : Prop :=
  ∀ f : E, sys.op f = f → T f = f

/-- Definitional unfolding of `CondExpPreservingSystem.IsErgodic`. -/
lemma CondExpPreservingSystem.isErgodic_def {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic = ∀ f : E, sys.op f = f → T f = f := rfl

/-- Unfolding characterization of `CondExpPreservingSystem.IsErgodic`. -/
@[simp, grind =]
lemma CondExpPreservingSystem.isErgodic_iff {e : E} {T : E →ₗ[ℝ] E}
    {sys : CondExpPreservingSystem E e T} :
    sys.IsErgodic ↔ ∀ f : E, sys.op f = f → T f = f := Iff.rfl

/-- Ergodicity is equivalent to the inclusion `invariantSet S ⊆ Set.range T`. -/
theorem CondExpPreservingSystem.isErgodic_iff_invariantSet_subset_range {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔ invariantSet sys.op ⊆ Set.range T := by
  refine ⟨fun h f hf ↦ ⟨f, h f hf⟩, fun h f hf ↦ ?_⟩
  obtain ⟨x, hx⟩ := h hf
  rw [← hx, sys.triple.idem]

private theorem CondExpPreservingSystem.op_compOf_posPart_sub_eq_self {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : E} (hf : sys.op f = f) (c : ℝ) :
    sys.op (VectorLattice.compOf e (f - c • e)⁺) = VectorLattice.compOf e (f - c • e)⁺ := by
  set y : E := (f - c • e)⁺
  set p : E := VectorLattice.compOf e y
  let u : ℕ → E := fun n ↦ e ⊓ (n • y)
  have hu_mono : Monotone u := fun m n hmn ↦
    inf_le_inf_left e (nsmul_le_nsmul_left (posPart_nonneg _) hmn)
  have hu_lub : IsLUB (Set.range u) p :=
    VectorLattice.isLUB_inf_nsmul_compOf sys.triple.nonneg_unit (posPart_nonneg _)
  have hu_conv : VectorLattice.OrderTendsto u p :=
    VectorLattice.OrderTendsto.of_monotone_isLUB hu_mono hu_lub
  have hop_conv : VectorLattice.OrderTendsto (sys.op ∘ u) (sys.op p) :=
    sys.isOrderContinuous_op.orderTendsto hu_conv
  have hop_eq : (sys.op ∘ u) = u := by
    funext n
    dsimp only [Function.comp_apply, u, y]
    calc sys.op (e ⊓ (n • (f - c • e)⁺))
        = sys.op e ⊓ sys.op (n • (f - c • e)⁺) := sys.isLatticeHom_op.map_inf _ _
      _ = e ⊓ (n • sys.op (f - c • e)⁺) := by rw [sys.op_unit, map_nsmul]
      _ = e ⊓ (n • (sys.op (f - c • e))⁺) := by rw [sys.isLatticeHom_op.map_posPart]
      _ = e ⊓ (n • (sys.op f - c • sys.op e)⁺) := by rw [map_sub, map_smul]
      _ = e ⊓ (n • (f - c • e)⁺) := by rw [hf, sys.op_unit]
  exact (hop_eq ▸ hop_conv).unique hu_conv

/-- A conditional expectation preserving system `(E, T, S, e)` is ergodic if and only if
`S p = p → T p = p` holds for every fragment `p` of `e`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_isFragment {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔ ∀ p : E, VectorLattice.IsFragment p e → sys.op p = p → T p = p := by
  refine ⟨fun herg p _ hp ↦ herg p hp, fun hfrag ↦ ?_⟩
  have hnonneg : ∀ f : E, 0 ≤ f → sys.op f = f → T f = f := by
    intro f hf0 hf
    have hstep_fix : ∀ n : ℕ, T (VectorLattice.freudenthalStep e f n) =
        VectorLattice.freudenthalStep e f n := by
      intro n
      rw [VectorLattice.freudenthalStep_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      congr 1
      exact hfrag _ (VectorLattice.isFragment_compOf e _)
        (sys.op_compOf_posPart_sub_eq_self hf ((k : ℝ) * (2 : ℝ)⁻¹ ^ n))
    have hf_conv : VectorLattice.OrderTendsto (VectorLattice.freudenthalStep e f) f :=
      VectorLattice.orderTendsto_freudenthalStep sys.triple.isWeakOrderUnit hf0
    have hTf_conv : VectorLattice.OrderTendsto (T ∘ VectorLattice.freudenthalStep e f) (T f) :=
      sys.triple.isOrderContinuous.orderTendsto hf_conv
    have hcomp_eq : (T ∘ VectorLattice.freudenthalStep e f) = VectorLattice.freudenthalStep e f :=
      funext hstep_fix
    exact (hcomp_eq ▸ hTf_conv).unique hf_conv
  intro f hf
  have hfp : sys.op f⁺ = f⁺ := by rw [sys.isLatticeHom_op.map_posPart, hf]
  have hfn : sys.op f⁻ = f⁻ := by rw [sys.isLatticeHom_op.map_negPart, hf]
  rw [← posPart_sub_negPart f, map_sub, hnonneg f⁺ (posPart_nonneg f) hfp,
    hnonneg f⁻ (negPart_nonneg f) hfn]

private theorem CondExpPreservingSystem.op_fragment_eq_self_of_mem_range {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {p : E} (hp : VectorLattice.IsFragment p e)
    (hpR : p ∈ LinearMap.range T) :
    sys.op p = p := by
  have he : 0 ≤ e := sys.triple.nonneg_unit
  have hTp : T p = p := sys.triple.mem_range_self.mp hpR
  have hSp_frag : VectorLattice.IsFragment (sys.op p) e :=
    isFragment_of_latticeHom sys.isLatticeHom_op sys.op_unit hp
  have hp0 : 0 ≤ p := (hp.nonneg_of_nonneg he).1
  have hpI : p ∈ VectorLattice.principalOrderIdeal e := hp.mem_principalOrderIdeal he
  have hSp0 : 0 ≤ sys.op p := (hSp_frag.nonneg_of_nonneg he).1
  have hSpI : sys.op p ∈ VectorLattice.principalOrderIdeal e := hSp_frag.mem_principalOrderIdeal he
  have hprod_inf : VectorLattice.idealPosMul e p (sys.op p) = p ⊓ sys.op p :=
    idealPosMul_fragment_eq_inf he hp hSp_frag
  have hT_prod : T (VectorLattice.idealPosMul e p (sys.op p)) = T p := by
    calc T (VectorLattice.idealPosMul e p (sys.op p))
        = VectorLattice.idealPosMul e p (T (sys.op p)) :=
          sys.triple.averaging_posMul hpR hp0 hpI hSp0 hSpI
      _ = VectorLattice.idealPosMul e p (T p) := by rw [sys.comp_op p]
      _ = VectorLattice.idealPosMul e p p := by rw [hTp]
      _ = p ⊓ p := idealPosMul_fragment_eq_inf he hp hp
      _ = p := inf_idem p
      _ = T p := hTp.symm
  have hprod_le_p : VectorLattice.idealPosMul e p (sys.op p) ≤ p := by
    rw [hprod_inf]
    exact inf_le_left
  have hprod_eq_p : VectorLattice.idealPosMul e p (sys.op p) = p :=
    LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq sys.triple.isStrictlyPositive hprod_le_p hT_prod
  have hp_le_Sp : p ≤ sys.op p := by
    have hinf_eq : p ⊓ sys.op p = p := hprod_inf ▸ hprod_eq_p
    exact inf_eq_left.mp hinf_eq
  exact (LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq sys.triple.isStrictlyPositive
    hp_le_Sp (sys.comp_op p).symm).symm

/-- In a conditional expectation preserving system `(E, T, S, e)`, the operator `S` fixes every
element of the range of `T`: `S f = f` for all `f ∈ Set.range T` (`S ∘ T = T`). -/
theorem CondExpPreservingSystem.op_eq_self_of_mem_range {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : E} (hf : f ∈ Set.range T) :
    sys.op f = f := by
  let _ : VectorLattice.IsVectorSublattice (LinearMap.range T) :=
    sys.triple.isVectorSublattice_range
  let _ : VectorLattice.IsDedekindComplete ↥(LinearMap.range T) :=
    sys.triple.isDedekindComplete_range
  let eR : LinearMap.range T := ⟨e, sys.triple.unit_mem_range⟩
  have heR : VectorLattice.IsWeakOrderUnit eR := sys.triple.isWeakOrderUnit_range
  have hnonneg : ∀ u : E, u ∈ LinearMap.range T → 0 ≤ u → sys.op u = u := by
    intro u huR hu0
    let uR : LinearMap.range T := ⟨u, huR⟩
    have huR_conv : VectorLattice.OrderTendsto (VectorLattice.freudenthalStep eR uR) uR :=
      VectorLattice.orderTendsto_freudenthalStep heR hu0
    have hu_conv : VectorLattice.OrderTendsto
        (fun n ↦ ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E)) u :=
      orderTendsto_of_regularSublattice sys.triple.isRegularSublattice_range huR_conv
    have hstep_fix : ∀ n : ℕ,
        sys.op ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E) =
          ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E) := by
      intro n
      obtain ⟨m, c, pR, _, hpR, _, _, hstepR⟩ :=
        VectorLattice.freudenthalStep_isStep heR.nonneg uR n
      have hstep_val : ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E) =
          ∑ i : Fin m, c i • (pR i : E) := by
        simpa using congrArg Subtype.val hstepR
      rw [hstep_val, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      congr 1
      have hpi_frag : VectorLattice.IsFragment (pR i : E) e := by
        have hfi : |(pR i)| ⊓ |eR - pR i| = 0 := hpR i
        exact congrArg Subtype.val hfi
      exact sys.op_fragment_eq_self_of_mem_range hpi_frag (pR i).2
    have hop_conv : VectorLattice.OrderTendsto
        (sys.op ∘ fun n ↦ ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E))
        (sys.op u) :=
      sys.isOrderContinuous_op.orderTendsto hu_conv
    have hcomp_eq :
        (sys.op ∘ fun n ↦ ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E)) =
          fun n ↦ ((VectorLattice.freudenthalStep eR uR n : LinearMap.range T) : E) :=
      funext hstep_fix
    exact (hcomp_eq ▸ hop_conv).unique hu_conv
  have hfR : f ∈ LinearMap.range T := hf
  have hfp : sys.op f⁺ = f⁺ := hnonneg f⁺ (sys.triple.posPart_mem_range hfR) (posPart_nonneg f)
  have hfn : sys.op f⁻ = f⁻ := hnonneg f⁻ (sys.triple.negPart_mem_range hfR) (negPart_nonneg f)
  rw [← posPart_sub_negPart f, map_sub, hfp, hfn]

/-- Operator identity `S (T x) = T x` for every `x : E`. -/
@[simp, grind =]
theorem CondExpPreservingSystem.op_map {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (x : E) :
    sys.op (T x) = T x :=
  sys.op_eq_self_of_mem_range ⟨x, rfl⟩

/-- If `(E, e, T)` is a conditional Riesz triple and `p` is a fragment of `e` whose image `T p` is
also a fragment of `e`, then `T p = p`. -/
theorem map_eq_self_of_isFragment_map {e : E} {T : E →ₗ[ℝ] E}
    (hT : VectorLattice.ConditionalRieszTriple E e T) {p : E}
    (hp : VectorLattice.IsFragment p e) (hTp : VectorLattice.IsFragment (T p) e) :
    T p = p := by
  have he : 0 ≤ e := hT.nonneg_unit
  have hp0 : 0 ≤ p := (hp.nonneg_of_nonneg he).1
  have hpI : p ∈ VectorLattice.principalOrderIdeal e := hp.mem_principalOrderIdeal he
  have hTp0 : 0 ≤ T p := (hTp.nonneg_of_nonneg he).1
  have hTpI : T p ∈ VectorLattice.principalOrderIdeal e := hTp.mem_principalOrderIdeal he
  have hprod_inf : VectorLattice.idealPosMul e p (T p) = p ⊓ T p :=
    idealPosMul_fragment_eq_inf he hp hTp
  have hT_prod : T (VectorLattice.idealPosMul e p (T p)) = T p := by
    calc T (VectorLattice.idealPosMul e p (T p))
        = T (VectorLattice.idealPosMul e (T p) p) := by
          rw [VectorLattice.idealPosMul_comm he hp0 hTp0 hpI hTpI]
      _ = VectorLattice.idealPosMul e (T p) (T p) := hT.averaging_posMul_map hp0 hpI hp0 hpI
      _ = (T p) ⊓ (T p) := idealPosMul_fragment_eq_inf he hTp hTp
      _ = T p := inf_idem (T p)
  have hprod_le : VectorLattice.idealPosMul e p (T p) ≤ p := by
    rw [hprod_inf]
    exact inf_le_left
  have hprod_eq : VectorLattice.idealPosMul e p (T p) = p :=
    LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq hT.isStrictlyPositive hprod_le hT_prod
  have hp_le_Tp : p ≤ T p := by
    have hinf_eq : p ⊓ T p = p := hprod_inf ▸ hprod_eq
    exact inf_eq_left.mp hinf_eq
  exact (LinearMap.IsStrictlyPositive.eq_of_le_of_map_eq hT.isStrictlyPositive
    hp_le_Tp (hT.idem p).symm).symm

end ErgodicityAndLemmas

/-! ### Section 3: Non-Vacuity Witness on `Fin 2 → ℝ` -/

section Fin2Witness

/-- Coordinate-swap linear operator on `Fin 2 → ℝ`, mapping `(x 0, x 1)` to `(x 1, x 0)`. -/
def swapFin2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := fun i ↦ if i = 0 then x 1 else x 0
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' r x := by
    funext i
    fin_cases i <;> simp

lemma swapFin2_def :
    swapFin2 =
      { toFun := fun x i ↦ if i = 0 then x 1 else x 0
        map_add' := fun x y ↦ by funext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by funext i; fin_cases i <;> simp } := rfl

@[simp, grind =]
lemma swapFin2_apply_zero (x : Fin 2 → ℝ) : swapFin2 x 0 = x 1 := rfl

@[simp, grind =]
lemma swapFin2_apply_one (x : Fin 2 → ℝ) : swapFin2 x 1 = x 0 := rfl

@[simp, grind =]
lemma swapFin2_swapFin2 (x : Fin 2 → ℝ) : swapFin2 (swapFin2 x) = x := by
  funext i
  fin_cases i <;> simp

/-- `swapFin2` is a Riesz homomorphism on `Fin 2 → ℝ`. -/
theorem isLatticeHom_swapFin2 : VectorLattice.IsLatticeHom swapFin2 := by
  intro x y
  funext i
  fin_cases i <;> simp

/-- `swapFin2` is order continuous on `Fin 2 → ℝ`. -/
theorem isOrderContinuous_swapFin2 : VectorLattice.IsOrderContinuous swapFin2 := by
  intro Γ _ _ _ x a hx
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := hx
  refine ⟨swapFin2 '' S, ⟨swapFin2 s₀, s₀, hs₀, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact hdir.mono_comp fun _ _ h ↦ isLatticeHom_swapFin2.monotone h
  · rintro _ ⟨s, hs, rfl⟩
    simpa using isLatticeHom_swapFin2.monotone (hglb.1 hs)
  · intro w hw
    have hsw : swapFin2 w ∈ lowerBounds S := fun s hs ↦ by
      have hle : w ≤ swapFin2 s := hw ⟨s, hs, rfl⟩
      simpa using isLatticeHom_swapFin2.monotone hle
    have hsw0 : swapFin2 w ≤ 0 := hglb.2 hsw
    simpa using isLatticeHom_swapFin2.monotone hsw0
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hle : |x α - a| ≤ s := hα₀ α hα
    calc |swapFin2 (x α) - swapFin2 a|
        = |swapFin2 (x α - a)| := by rw [← map_sub]
      _ = swapFin2 |x α - a| := (isLatticeHom_swapFin2.map_abs _).symm
      _ ≤ swapFin2 s := isLatticeHom_swapFin2.monotone hle

/-- Canonical non-vacuity witness: `(Fin 2 → ℝ, avgFin2, swapFin2, fun _ ↦ 1)` is a conditional
expectation preserving system. -/
noncomputable def fin2SwapSystem :
    CondExpPreservingSystem (Fin 2 → ℝ) (fun _ ↦ 1) VectorLattice.avgFin2 where
  triple := VectorLattice.conditionalRieszTriple_fin2
  op := swapFin2
  isLatticeHom_op := isLatticeHom_swapFin2
  isOrderContinuous_op := isOrderContinuous_swapFin2
  op_unit := by
    funext i
    fin_cases i <;> simp
  comp_op x := by
    funext i
    fin_cases i <;> simp [VectorLattice.avgFin2_apply, add_comm]

/-- `fin2SwapSystem` is ergodic. -/
theorem fin2SwapSystem_isErgodic : fin2SwapSystem.IsErgodic := by
  intro f hf
  have h10 : f 1 = f 0 := congrFun hf 0
  funext i
  fin_cases i <;> simp [VectorLattice.avgFin2_apply, h10]

/-- Non-ergodic conditional expectation preserving system witness: `(Fin 2 → ℝ, avgFin2, id, 1)`
satisfies all system axioms and fails `IsErgodic`. -/
noncomputable def fin2IdSystem :
    CondExpPreservingSystem (Fin 2 → ℝ) (fun _ ↦ 1) VectorLattice.avgFin2 where
  triple := VectorLattice.conditionalRieszTriple_fin2
  op := LinearMap.id
  isLatticeHom_op _ _ := rfl
  isOrderContinuous_op _ _ _ _ _ _ hx := hx
  op_unit := rfl
  comp_op _ := rfl

/-- `fin2IdSystem` is not ergodic (`IsErgodic` is non-tautological). -/
theorem fin2IdSystem_not_isErgodic : ¬ fin2IdSystem.IsErgodic := by
  intro h
  have h10 := h (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) rfl
  have hval := congrFun h10 0
  simp [VectorLattice.avgFin2_apply] at hval

end Fin2Witness

end Papers.arxiv_2312_12454
