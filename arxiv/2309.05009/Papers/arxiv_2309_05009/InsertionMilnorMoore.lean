module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import PaperLib.Algebra.Bialgebra.PrimitiveEmbedding
public import PaperLib.Algebra.Category.LieAlgCat
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Papers.arxiv_2309_05009.InsertionBialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Equiv

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Primitive Lie Algebra, Polynomial Generation, and Cartier–Milnor–Moore for `HAdjInsert`

Formalizes the remainder of Section 4.2 (`main.tex`, lines
4260–4336) of Zhou Mai (`arXiv:2309.05009v1`):

- `cor_4_1_isConn_iff_comulInsert_single`, `cor_4_1_isConn_iff_isPrimitiveElem_insert`,
  `mem_primitiveLieSubalgebra_insert_iff`, `primitiveLieSubalgebra_insert_eq_span`, and
  `connPrimBasis`: characterization and basis of the primitive Lie subalgebra
  `P(HAdjInsert) = Span_ℂ { {M} | {M} connected }`.
- `eq_4_12_bracket_coe`, `eq_4_13_lieBracket_conn`, `eq_4_13_bracket_mem`: Equations
  (4.12)–(4.13) expressing the insertion commutator `[{M}, {N}]` via single-vertex insertions
  `M ↪ N` and `N ↪ M`, showing `P(HAdjInsert)` is closed under the Lie bracket.
- `prop_single_mem_adjoin_primitive`, `prop_adjoin_primitive_eq_top`: direct strong induction on
  connected-component count `compCount` using Equation (4.6) and Remark 3.1(2) proving that every
  basis class `{M}` is a polynomial in `P(HAdjInsert)`.
- `milnorMooreBialgEquiv : UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ
  HAdjInsert) ≃ₐc[ℂ] HAdjInsert`, `milnorMooreBialgEquiv_antipode`, and
  `milnorMooreDualBialgEquiv`: full unconditional Cartier–Milnor–Moore Hopf-algebra isomorphism
  over `ℂ` proved via PBW symmetrization and `Bialgebra.injective_symmPrimMap` under standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct

/-! ### Primitive elements and the connected basis of `P(HAdjInsert)` -/

/-- A basis element `{M}` in `HAdjInsert` is connected if and only if
`Δ₁({M}) = {M} ⊗ {0} + {0} ⊗ {M}` (`main.tex` lines 4260–4268). -/
theorem cor_4_1_isConn_iff_comulInsert_single (x : AdjClass) :
    x.IsConn ↔
      Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1) =
        HAdjInsert.single x 1 ⊗ₜ[ℂ] (1 : HAdjInsert) +
          (1 : HAdjInsert) ⊗ₜ[ℂ] HAdjInsert.single x 1 := by
  have hne : (x.autCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.autCard_pos.ne'
  have heq : scaledDualBialgEquiv (HAdjInsert.single x 1) = (x.autCard : ℂ) • dualBasis x := by
    rw [scaledDualBialgEquiv_apply, prop_4_3_scaledDualEquiv_single]
  let φ : HAdjInsert ≃ₗc[ℂ] HAdjDual := scaledDualBialgEquiv.toCoalgEquiv
  have hinj : Function.Injective
      (_root_.TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap) :=
    (_root_.TensorProduct.congr φ.toLinearEquiv φ.toLinearEquiv).injective
  have hcomp :
      _root_.TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap
          (Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1)) =
        (x.autCard : ℂ) • Coalgebra.comul (R := ℂ) (dualBasis x) := by
    have hc := CoalgHomClass.map_comp_comul_apply scaledDualBialgEquiv (HAdjInsert.single x 1)
    change _root_.TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap
        (Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1)) =
      Coalgebra.comul (R := ℂ) (scaledDualBialgEquiv (HAdjInsert.single x 1)) at hc
    rw [hc, heq, map_smul]
  have hrhs :
      _root_.TensorProduct.map φ.toLinearEquiv.toLinearMap φ.toLinearEquiv.toLinearMap
          (HAdjInsert.single x 1 ⊗ₜ[ℂ] (1 : HAdjInsert) +
            (1 : HAdjInsert) ⊗ₜ[ℂ] HAdjInsert.single x 1) =
        (x.autCard : ℂ) •
          (dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x) := by
    rw [map_add, _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul]
    change scaledDualBialgEquiv (HAdjInsert.single x 1) ⊗ₜ[ℂ] scaledDualBialgEquiv 1 +
        scaledDualBialgEquiv 1 ⊗ₜ[ℂ] scaledDualBialgEquiv (HAdjInsert.single x 1) = _
    rw [heq, map_one]
    simp only [_root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, smul_add]
  have hmap : Coalgebra.comul (R := ℂ) (HAdjInsert.single x 1) =
      HAdjInsert.single x 1 ⊗ₜ[ℂ] (1 : HAdjInsert) +
        (1 : HAdjInsert) ⊗ₜ[ℂ] HAdjInsert.single x 1 ↔
      Coalgebra.comul (R := ℂ) (dualBasis x) =
        dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x := by
    rw [← hinj.eq_iff, hcomp, hrhs]
    exact ⟨fun h ↦ smul_right_injective _ hne h, fun h ↦ congrArg ((x.autCard : ℂ) • ·) h⟩
  exact (cor_4_1_isConn_iff_comul_dualBasis x).trans hmap.symm

/-- Connectedness of `{M}` is equivalent to primitivity of `HAdjInsert.single {M} 1` in
`HAdjInsert` (`main.tex` lines 4262–4279). -/
theorem cor_4_1_isConn_iff_isPrimitiveElem_insert (x : AdjClass) :
    x.IsConn ↔ Bialgebra.IsPrimitiveElem ℂ (HAdjInsert.single x 1) := by
  rw [cor_4_1_isConn_iff_comulInsert_single, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
    add_comm (HAdjInsert.single x 1 ⊗ₜ[ℂ] (1 : HAdjInsert))]

section PrimitiveSubalgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Support characterization for `P(HAdjInsert)`: `a ∈ P(HAdjInsert)` iff every basis class in
`a.toHAdj.support` is connected. -/
theorem mem_primitiveLieSubalgebra_insert_iff (a : HAdjInsert) :
    a ∈ Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert ↔ ∀ x ∈ a.toHAdj.support, x.IsConn := by
  classical
  have hcoeff : ∀ x : AdjClass,
      (scaledDualBialgEquiv a).coeff x = a.toHAdj.coeff x * (x.autCard : ℂ) := fun x ↦ by
    rw [scaledDualBialgEquiv_apply, prop_4_3_scaledDualEquiv_eq_toHAdj]
    conv_lhs => rw [← a.toHAdj.sum_single, map_sum, HAdjDual.coeff_sum]
    have hsing : ∀ y : AdjClass,
        (scaledDualEquivLinear (a.toHAdj.coeff y • HAdj.single y 1)).coeff x =
          if y = x then a.toHAdj.coeff y * (y.autCard : ℂ) else 0 := fun y ↦ by
      rw [map_smul, scaledDualEquivLinear_single, one_mul, HAdjDual.coeff_smul,
        HAdjDual.coeff_smul, HAdjDual.coeff_dualBasis]
      by_cases hxy : y = x
      · subst hxy; simp [mul_comm]
      · simp [hxy]
    rw [Finset.sum_congr rfl fun y _ ↦ hsing y, Finset.sum_ite_eq']
    by_cases hx : x ∈ a.toHAdj.support
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hx0 : a.toHAdj.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
      rw [hx0, zero_mul]
  have heq : (scaledDualBialgEquiv a).support = a.toHAdj.support := by
    ext x
    rw [HAdjDual.mem_support_iff, hcoeff, mul_ne_zero_iff,
      and_iff_left (Nat.cast_ne_zero.mpr x.autCard_pos.ne')]
    exact Finsupp.mem_support_iff.symm
  have hprim : a ∈ Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert ↔
      scaledDualBialgEquiv a ∈ Bialgebra.primitiveLieSubalgebra ℂ HAdjDual := by
    rw [Bialgebra.mem_primitiveLieSubalgebra, Bialgebra.mem_primitiveLieSubalgebra]
    constructor
    · intro ha
      exact ((BialgHom.mapPrimitiveLieHom scaledDualBialgEquiv.toBialgHom) ⟨a, ha⟩).2
    · intro ha
      have hback :=
        ((BialgHom.mapPrimitiveLieHom scaledDualBialgEquiv.symm.toBialgHom)
          ⟨scaledDualBialgEquiv a, ha⟩).2
      change Bialgebra.IsPrimitiveElem ℂ
        (scaledDualBialgEquiv.symm (scaledDualBialgEquiv a)) at hback
      simpa only [BialgEquiv.symm_apply_apply] using hback
  rw [hprim, eq_4_3_mem_primitiveLieSubalgebra_iff, heq]

/-- `P(HAdjInsert) = Span_ℂ { {M} | {M} connected }` (`main.tex` lines 4271–4276). -/
theorem primitiveLieSubalgebra_insert_eq_span :
    (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Submodule ℂ HAdjInsert) =
      Submodule.span ℂ
        ((fun x : AdjClass ↦ HAdjInsert.single x 1) '' {x : AdjClass | x.IsConn}) := by
  classical
  ext a
  rw [LieSubalgebra.mem_toSubmodule, mem_primitiveLieSubalgebra_insert_iff]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · rw [← a.sum_single]
    exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, ha x hx, rfl⟩)
  · induction ha using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨y, hy, rfl⟩ := hmem
      intro x hx
      rw [HAdjInsert.toHAdj_single] at hx
      exact (Finset.mem_singleton.mp (HAdj.support_single_subset hx)) ▸ hy
    | zero =>
      intro x hx
      rw [HAdjInsert.toHAdj_zero] at hx
      have hne : (0 : HAdj).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
      simp at hne
    | add u v _ _ ihu ihv =>
      intro x hx
      rw [HAdjInsert.toHAdj_add] at hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      exacts [ihu x h, ihv x h]
    | smul c u _ ihu =>
      intro x hx
      rw [HAdjInsert.toHAdj_smul] at hx
      exact ihu x (Finsupp.support_smul hx)

private noncomputable def connPrimVec (c : ConnClass) :
    Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert :=
  ⟨HAdjInsert.single c.1 1,
    Bialgebra.mem_primitiveLieSubalgebra.mpr
      ((cor_4_1_isConn_iff_isPrimitiveElem_insert c.1).mp c.2)⟩

private lemma linearIndependent_connPrimVec : LinearIndependent ℂ connPrimVec := by
  classical
  rw [linearIndependent_iff']
  intro s g hg c hc
  have hcoe : (∑ d ∈ s, g d • (connPrimVec d : HAdjInsert)) = 0 := by
    have hval := congrArg (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert).subtype hg
    simpa only [map_sum, map_smul, map_zero, Submodule.coe_subtype] using hval
  have hcoeff := congrArg (fun z : HAdjInsert ↦ z.toHAdj.coeff c.1) hcoe
  rw [HAdjInsert.toHAdj_sum, HAdj.coeff_sum, HAdjInsert.toHAdj_zero, HAdj.coeff_zero,
    Finsupp.zero_apply] at hcoeff
  change (Finsupp.lapply (R := ℂ) c.1)
      (∑ d ∈ s, (g d • (connPrimVec d : HAdjInsert)).toHAdj.coeff) = 0 at hcoeff
  rw [map_sum] at hcoeff
  have hterm : ∀ d ∈ s, (g d • (connPrimVec d : HAdjInsert)).toHAdj.coeff c.1 =
      g d * (Finsupp.single d.1 (1 : ℂ)) c.1 := fun d _ ↦ by
    simp only [connPrimVec, HAdjInsert.toHAdj_smul, HAdjInsert.toHAdj_single,
      HAdj.coeff_smul, HAdj.coeff_single, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ d ∈ s, (g d • (connPrimVec d : HAdjInsert)).toHAdj.coeff c.1) = 0 at hcoeff
  rw [Finset.sum_congr rfl hterm] at hcoeff
  have hsum : (∑ d ∈ s, g d * (Finsupp.single d.1 (1 : ℂ)) c.1) = g c := by
    rw [Finset.sum_eq_single c
      (fun d _ hdc ↦ by
        rw [Finsupp.single_eq_of_ne (fun h ↦ hdc (Subtype.ext h.symm)), mul_zero])
      (fun hnc ↦ (hnc hc).elim), Finsupp.single_eq_same, mul_one]
  exact hsum.symm.trans hcoeff

private lemma span_connPrimVec_eq_top : ⊤ ≤ Submodule.span ℂ (Set.range connPrimVec) := by
  intro a _
  have ha := (mem_primitiveLieSubalgebra_insert_iff a.1).mp a.2
  have hsum : a = ∑ x ∈ a.1.toHAdj.support.attach,
      a.1.toHAdj.coeff x.1 • connPrimVec ⟨x.1, ha x.1 x.2⟩ := by
    apply Subtype.ext
    have hcoe : ((∑ x ∈ a.1.toHAdj.support.attach,
          a.1.toHAdj.coeff x.1 • connPrimVec ⟨x.1, ha x.1 x.2⟩ :
          Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) : HAdjInsert) =
        ∑ x ∈ a.1.toHAdj.support.attach, a.1.toHAdj.coeff x.1 • HAdjInsert.single x.1 1 := by
      have hsub := map_sum (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert).subtype
        (fun x : a.1.toHAdj.support ↦ a.1.toHAdj.coeff x.1 • connPrimVec ⟨x.1, ha x.1 x.2⟩)
        a.1.toHAdj.support.attach
      exact hsub.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hcoe, Finset.sum_attach (s := a.1.toHAdj.support)
      (f := fun x ↦ a.1.toHAdj.coeff x • HAdjInsert.single x 1), a.1.sum_single]
  rw [hsum]
  exact sum_mem fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Canonical `ℂ`-basis of `P(HAdjInsert)` indexed by connected isomorphism classes `ConnClass`. -/
noncomputable def connPrimBasis :
    Module.Basis ConnClass ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) :=
  Module.Basis.mk linearIndependent_connPrimVec span_connPrimVec_eq_top

@[simp]
theorem connPrimBasis_apply (c : ConnClass) :
    (connPrimBasis c : HAdjInsert) = HAdjInsert.single c.1 1 := by
  rw [connPrimBasis, Module.Basis.mk_apply]; rfl

/-! ### Equations (4.12)–(4.13): Lie bracket on `P(HAdjInsert)` -/

/-- Explicit commutator formula `[x, y] = x * y - y * x` in `P(HAdjInsert)` (`main.tex`
Eq. (4.12), lines 4285–4288). -/
theorem eq_4_12_bracket_coe (x y : Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) :
    (⁅x, y⁆ : HAdjInsert) = x.1 * y.1 - y.1 * x.1 := rfl

/-- Equation (4.13) (`main.tex` lines 4291–4296): for connected matrices `M` and `N`,
`[{M}, {N}] = ∑_{(j, τ_j)} {(M ↪_{(j, τ_j)} N)} - ∑_{(i, ι_i)} {(N ↪_{(i, ι_i)} M)}`. -/
theorem eq_4_13_lieBracket_conn {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {M : SymMat V} {N : SymMat W} (hM : M.IsConn) (hN : N.IsConn) :
    let x := AdjClass.ofSymMat M hM.noIsolated
    let y := AdjClass.ofSymMat N hN.noIsolated
    HAdjInsert.single x 1 * HAdjInsert.single y 1 -
        HAdjInsert.single y 1 * HAdjInsert.single x 1 =
      (∑ w₀ : W, ∑ τ : SingleDecompMap (W := V) N w₀,
          HAdjInsert.single (AdjClass.ofSymMat (N.insertSingle M w₀ τ)
            (SymMat.noIsolated_insertSingle hN.noIsolated hM.noIsolated w₀ τ)) 1) -
        (∑ v₀ : V, ∑ ι : SingleDecompMap (W := W) M v₀,
          HAdjInsert.single (AdjClass.ofSymMat (M.insertSingle N v₀ ι)
            (SymMat.noIsolated_insertSingle hM.noIsolated hN.noIsolated v₀ ι)) 1) := by
  intro x y
  apply HAdjInsert.ext
  have hL := def_4_1_eq_4_6_single hN.noIsolated hM
  have hR := def_4_1_eq_4_6_single hM.noIsolated hN
  simp only [HAdjInsert.toHAdj_sub, HAdjInsert.toHAdj_mul, HAdjInsert.toHAdj_single,
    HAdjInsert.toHAdj_sum]
  rw [hL, hR, mul_comm y x]
  abel

/-- Every term of Equation (4.13) is connected (`prop_3_2_insertSingle_isConn`), hence
`[{M}, {N}] ∈ P(HAdjInsert)` (`main.tex` lines 4297–4300). -/
theorem eq_4_13_bracket_mem {V W : Type*} [Fintype V] [Fintype W]
    {M : SymMat V} {N : SymMat W} (hM : M.IsConn) (hN : N.IsConn) :
    let x := AdjClass.ofSymMat M hM.noIsolated
    let y := AdjClass.ofSymMat N hN.noIsolated
    HAdjInsert.single x 1 * HAdjInsert.single y 1 -
        HAdjInsert.single y 1 * HAdjInsert.single x 1 ∈
      Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert := by
  classical
  intro x y
  rw [eq_4_13_lieBracket_conn hM hN]
  refine (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert).sub_mem ?_ ?_
  · refine sum_mem fun w₀ _ ↦ sum_mem fun τ _ ↦ ?_
    exact Bialgebra.mem_primitiveLieSubalgebra.mpr
      ((cor_4_1_isConn_iff_isPrimitiveElem_insert _).mp
        ((AdjClass.isConn_ofSymMat _ _).mpr (prop_3_2_insertSingle_isConn hN hM w₀ τ)))
  · refine sum_mem fun v₀ _ ↦ sum_mem fun ι _ ↦ ?_
    exact Bialgebra.mem_primitiveLieSubalgebra.mpr
      ((cor_4_1_isConn_iff_isPrimitiveElem_insert _).mp
        ((AdjClass.isConn_ofSymMat _ _).mpr (prop_3_2_insertSingle_isConn hM hN v₀ ι)))

end PrimitiveSubalgebra

/-! ### Polynomial generation of `HAdjInsert` by `P(HAdjInsert)` (`main.tex` lines 4314–4327) -/

private lemma compCount_eq_sum_decompMulEquiv (x : AdjClass) :
    x.compCount = (Multiplicative.toAdd (AdjClass.decompMulEquiv x)).sum fun _ k ↦ k := by
  classical
  have hto : ∀ g : ConnClass →₀ ℕ,
      (AdjClass.decompMulEquiv.symm (Multiplicative.ofAdd g)).compCount =
        g.sum fun _ k ↦ k := by
    intro g
    induction g using Finsupp.induction with
    | zero => simp
    | single_add c k g' hc hk ih =>
      have hmul : AdjClass.decompMulEquiv.symm (Multiplicative.ofAdd (Finsupp.single c k + g')) =
          c.1 ^ k * AdjClass.decompMulEquiv.symm (Multiplicative.ofAdd g') := by
        apply AdjClass.decompMulEquiv.injective
        rw [AdjClass.decompMulEquiv.apply_symm_apply, map_mul, map_pow,
          c.2.decompMulEquiv_apply, AdjClass.decompMulEquiv.apply_symm_apply, ← ofAdd_nsmul,
          Finsupp.smul_single, smul_eq_mul, mul_one, ← ofAdd_add]
      have hpow : ∀ n : ℕ, (c.1 ^ n).compCount = n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, AdjClass.compCount_mul, ihn, c.2.compCount_eq_one]
      rw [hmul, AdjClass.compCount_mul, hpow k, ih, Finsupp.sum_add_index' (fun _ ↦ rfl)
        (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  simpa using hto (Multiplicative.toAdd (AdjClass.decompMulEquiv x))

private lemma exists_conn_factor_of_compCount_ge_two {x : AdjClass} (hx : 2 ≤ x.compCount) :
    ∃ (c₀ : ConnClass) (y : AdjClass), x = c₀.1 * y ∧ y.compCount + 1 = x.compCount ∧
      y ≠ 1 := by
  classical
  let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hx1 : x = 1 := AdjClass.decompMulEquiv.injective <|
      Multiplicative.toAdd.injective
        (h0.trans (congrArg Multiplicative.toAdd AdjClass.decompMulEquiv.map_one).symm)
    rw [hx1, AdjClass.compCount_one] at hx; omega
  obtain ⟨c₀, hc₀⟩ := Finsupp.support_nonempty_iff.mpr hμ_ne
  have hc₀_pos : 1 ≤ μ c₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc₀)
  let y : AdjClass :=
    AdjClass.decompMulEquiv.symm (Multiplicative.ofAdd (μ - Finsupp.single c₀ 1))
  have hmul : x = c₀.1 * y := by
    apply AdjClass.decompMulEquiv.injective; apply Multiplicative.toAdd.injective
    rw [map_mul, toAdd_mul, c₀.2.decompMulEquiv_apply, toAdd_ofAdd]
    dsimp only [y]; rw [AdjClass.decompMulEquiv.apply_symm_apply, toAdd_ofAdd]
    ext d
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    change μ d = (Finsupp.single c₀ 1) d + (μ d - (Finsupp.single c₀ 1) d)
    by_cases hd : c₀ = d
    · subst hd; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne (Ne.symm hd)]; omega
  have hcnt : y.compCount + 1 = x.compCount := by
    have h := congrArg AdjClass.compCount hmul
    rw [AdjClass.compCount_mul, c₀.2.compCount_eq_one] at h; omega
  have hy1 : y ≠ 1 := fun hy ↦ by rw [hy, AdjClass.compCount_one] at hcnt; omega
  exact ⟨c₀, y, hmul, hcnt, hy1⟩

private lemma exists_sigmaSum_conn_rep_poly (y : AdjClass) :
    ∃ (I₀ : Type) (_ : Fintype I₀) (_ : DecidableEq I₀)
      (V : I₀ → Type) (_ : ∀ i, Fintype (V i)) (_ : ∀ i, DecidableEq (V i))
      (B_fam : ∀ i : I₀, SymMat (V i)) (hB : ∀ i, (B_fam i).IsConn),
      y = AdjClass.ofSymMat (SymMat.sigmaSum B_fam)
        ((SymMat.noIsolated_sigmaSum_iff B_fam).mpr fun i ↦ (hB i).noIsolated) ∧
      y.compCount = Fintype.card I₀ := by
  classical
  let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv y)
  let rep (a : ConnClass) := AdjClass.exists_rep a.1
  let I₀ : Type := Σ a : μ.support, Fin (μ a.1)
  let V : I₀ → Type := fun p ↦ Fin (rep p.1.1).choose
  let B_fam : ∀ p : I₀, SymMat (V p) := fun p ↦ (rep p.1.1).choose_spec.choose
  have hNo : ∀ p : I₀, (B_fam p).NoIsolated :=
    fun p ↦ (rep p.1.1).choose_spec.choose_spec.choose
  have hEq : ∀ p : I₀, p.1.1.1 = AdjClass.ofSymMat (B_fam p) (hNo p) :=
    fun p ↦ (rep p.1.1).choose_spec.choose_spec.choose_spec
  have hConn : ∀ p : I₀, (B_fam p).IsConn := fun p ↦
    (AdjClass.isConn_ofSymMat (B_fam p) (hNo p)).mp (hEq p ▸ p.1.1.2)
  have hprod : (∏ p : I₀, AdjClass.ofSymMat (B_fam p) (hConn p).noIsolated) = y := by
    have h1 : (∏ p : I₀, AdjClass.ofSymMat (B_fam p) (hConn p).noIsolated) =
        ∏ p : I₀, p.1.1.1 := Finset.prod_congr rfl fun p _ ↦ (hEq p).symm
    rw [h1, Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply AdjClass.decompMulEquiv.injective; apply Multiplicative.toAdd.injective
    rw [Finset.prod_coe_sort μ.support fun a ↦ a.1 ^ μ a, map_prod, toAdd_prod]
    simp_rw [map_pow, toAdd_pow, fun a : ConnClass ↦ a.2.decompMulEquiv_apply, toAdd_ofAdd]
    have hsum : (∑ a ∈ μ.support, μ a • Finsupp.single a 1) = μ := by
      simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.sum_single μ
    exact hsum
  have hyEq : y = AdjClass.ofSymMat (SymMat.sigmaSum B_fam)
      ((SymMat.noIsolated_sigmaSum_iff B_fam).mpr fun i ↦ (hConn i).noIsolated) := by
    rw [AdjClass.ofSymMat_sigmaSum B_fam fun i ↦ (hConn i).noIsolated, hprod]
  have hcard : y.compCount = Fintype.card I₀ := by
    rw [compCount_eq_sum_decompMulEquiv]
    dsimp only [I₀]; rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_coe_sort μ.support (fun a ↦ μ a)).symm
  exact ⟨I₀, inferInstance, inferInstance, V, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    B_fam, hConn, hyEq, hcard⟩

private lemma isConn_of_compCount_eq_one {x : AdjClass} (hx : x.compCount = 1) : x.IsConn := by
  classical
  let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  have hsum : ∑ a ∈ μ.support, μ a = 1 := (compCount_eq_sum_decompMulEquiv x).symm.trans hx
  obtain ⟨c₀, hc₀, hpos⟩ : ∃ c₀ ∈ μ.support, 0 < μ c₀ := by
    have hne : μ.support.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sum_empty] at hsum; omega
    obtain ⟨c₀, hc₀⟩ := hne
    exact ⟨c₀, hc₀, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc₀)⟩
  have h1 : μ c₀ = 1 := by
    have hle := Finset.single_le_sum (f := fun a ↦ μ a) (fun _ _ ↦ Nat.zero_le _) hc₀
    omega
  have huniq : ∀ d ∈ μ.support, d = c₀ := fun d hd ↦ by
    by_contra hne
    have h2 : μ c₀ + μ d ≤ ∑ a ∈ μ.support, μ a := Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
      hc₀ hd (Ne.symm hne)
    have hd_pos : 0 < μ d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd)
    omega
  have hμ : μ = Finsupp.single c₀ 1 := by
    ext d
    by_cases hd : d = c₀
    · subst hd; simp [h1]
    · have hnot : d ∉ μ.support := fun hm ↦ hd (huniq d hm)
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hd]
  have hxEq : x = c₀.1 := AdjClass.decompMulEquiv.injective <|
    Multiplicative.toAdd.injective (by
      simpa [μ, c₀.2.decompMulEquiv_apply, toAdd_ofAdd] using hμ)
  exact hxEq ▸ c₀.2

private lemma compCount_eq_zero_iff_one {x : AdjClass} : x.compCount = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ AdjClass.compCount_one⟩
  by_contra hx1
  let μ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  have hμ_ne : μ ≠ 0 := fun h0' ↦ hx1 <| AdjClass.decompMulEquiv.injective <|
    Multiplicative.toAdd.injective
      (h0'.trans (congrArg Multiplicative.toAdd AdjClass.decompMulEquiv.map_one).symm)
  obtain ⟨c₀, hc₀⟩ := Finsupp.support_nonempty_iff.mpr hμ_ne
  have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc₀)
  have hle : μ c₀ ≤ x.compCount := by
    rw [compCount_eq_sum_decompMulEquiv]
    exact Finset.single_le_sum (f := fun a ↦ μ a) (fun _ _ ↦ Nat.zero_le _) hc₀
  omega

/-- Direct polynomial generation (`main.tex` lines 4314–4327): by induction on `compCount` using
Equation (4.6) and Remark 3.1(2), every basis element `{M}` is a polynomial in
`P(HAdjInsert)`. -/
theorem prop_single_mem_adjoin_primitive :
    ∀ x : AdjClass,
      HAdjInsert.single x 1 ∈
        Algebra.adjoin ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Set HAdjInsert) := by
  have hStrong : ∀ m : ℕ, ∀ x : AdjClass, x.compCount = m →
      HAdjInsert.single x 1 ∈
        Algebra.adjoin ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Set HAdjInsert) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x hx
      by_cases hm0 : m = 0
      · subst hm0
        rw [compCount_eq_zero_iff_one.mp hx, HAdjInsert.single_one_one]
        exact Subalgebra.one_mem _
      · by_cases hm1 : m = 1
        · subst hm1
          exact Algebra.subset_adjoin (Bialgebra.mem_primitiveLieSubalgebra.mpr
            ((cor_4_1_isConn_iff_isPrimitiveElem_insert x).mp (isConn_of_compCount_eq_one hx)))
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨c₀, y, hxy, hycnt, _⟩ := exists_conn_factor_of_compCount_ge_two (hx ▸ hm2)
          obtain ⟨_, N, hNoN, hcEq⟩ := AdjClass.exists_rep c₀.1
          have hN : N.IsConn := (AdjClass.isConn_ofSymMat N hNoN).mp (hcEq ▸ c₀.2)
          obtain ⟨I₀, _, _, V, _, _, B_fam, hB, hyEq, hycard⟩ :=
            exists_sigmaSum_conn_rep_poly y
          have hNoB : (SymMat.sigmaSum B_fam).NoIsolated :=
            (SymMat.noIsolated_sigmaSum_iff B_fam).mpr fun i ↦ (hB i).noIsolated
          have hmul46 := def_4_1_eq_4_6_single hNoB hN
          have hsubEq : HAdjInsert.single x 1 =
              HAdjInsert.single c₀.1 1 * HAdjInsert.single y 1 -
                ∑ v₀ : Σ i : I₀, V i,
                  ∑ ι : SingleDecompMap (W := Fin _) (SymMat.sigmaSum B_fam) v₀,
                    HAdjInsert.single
                      (AdjClass.ofSymMat ((SymMat.sigmaSum B_fam).insertSingle N v₀ ι)
                        (SymMat.noIsolated_insertSingle hNoB hN.noIsolated v₀ ι)) 1 := by
            apply HAdjInsert.ext
            simp only [HAdjInsert.toHAdj_sub, HAdjInsert.toHAdj_mul, HAdjInsert.toHAdj_single,
              HAdjInsert.toHAdj_sum]
            rw [hcEq, hyEq, hmul46, ← hcEq, ← hyEq, ← hxy]
            abel
          rw [hsubEq]
          refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _
              (Algebra.subset_adjoin (Bialgebra.mem_primitiveLieSubalgebra.mpr
                ((cor_4_1_isConn_iff_isPrimitiveElem_insert c₀.1).mp c₀.2)))
              (ih y.compCount (by omega) y rfl))
            (Subalgebra.sum_mem _ fun ⟨j, v₀⟩ _ ↦ Subalgebra.sum_mem _ fun ι _ ↦ ?_)
          have hrem := remark_3_1_insertSingle_sigmaSum_adjClass B_fam N
            (fun i ↦ (hB i).noIsolated) hN.noIsolated j v₀ ι
          have hinsConn : ((B_fam j).insertSingle N v₀ (ι.restrictSigma B_fam j v₀)).IsConn :=
            prop_3_2_insertSingle_isConn (hB j) hN v₀ _
          have hinsCnt :
              (AdjClass.ofSymMat ((SymMat.sigmaSum B_fam).insertSingle N ⟨j, v₀⟩ ι)
                (SymMat.noIsolated_insertSingle hNoB hN.noIsolated ⟨j, v₀⟩ ι)).compCount =
                y.compCount := by
            rw [hrem, AdjClass.compCount_mul,
              ((AdjClass.isConn_ofSymMat _ _).mpr hinsConn).compCount_eq_one]
            have hprod_cnt :
                (∏ i : {i : I₀ // i ≠ j},
                  AdjClass.ofSymMat (B_fam i.1) (hB i.1).noIsolated).compCount =
                  Fintype.card {i : I₀ // i ≠ j} := by
              classical
              have hfin : ∀ s : Finset {i : I₀ // i ≠ j},
                  (∏ i ∈ s, AdjClass.ofSymMat (B_fam i.1) (hB i.1).noIsolated).compCount =
                    s.card := fun s ↦ by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs =>
                  rw [Finset.prod_insert ha, AdjClass.compCount_mul,
                    ((AdjClass.isConn_ofSymMat _ _).mpr (hB a.1)).compCount_eq_one,
                    ihs, Finset.card_insert_of_notMem ha]; omega
              exact hfin Finset.univ
            rw [hprod_cnt, hycard, Fintype.card_subtype_compl]
            have hcard1 : Fintype.card {i : I₀ // i = j} = 1 :=
              Fintype.card_unique
            have hposI : 0 < Fintype.card I₀ := Fintype.card_pos_iff.mpr ⟨j⟩
            rw [hcard1]; omega
          exact ih _ (by omega) _ rfl
  exact fun x ↦ hStrong x.compCount x rfl

/-- `HAdjInsert` is generated as a `ℂ`-algebra by its primitive Lie subalgebra `P(HAdjInsert)`
(`main.tex` lines 4314–4327). -/
theorem prop_adjoin_primitive_eq_top :
    Algebra.adjoin ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Set HAdjInsert) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  rw [← a.sum_single]
  exact Subalgebra.sum_mem _ fun x _ ↦
    Subalgebra.smul_mem _ (prop_single_mem_adjoin_primitive x) _

/-! ### Cartier–Milnor–Moore isomorphism `U(P(HAdjInsert)) ≃ₐc[ℂ] HAdjInsert` -/

/-- Canonical `ℂ`-bialgebra homomorphism `U(P(HAdjInsert)) →ₐc[ℂ] HAdjInsert` extending the
inclusion of `P(HAdjInsert)` (`main.tex` lines 4301–4313). -/
noncomputable def milnorMooreBialgHom :
    UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) →ₐc[ℂ]
      HAdjInsert :=
  TauCeti.LieAlgCat.liftPrimitiveBialgHom LieHom.id

theorem milnorMooreBialgHom_ι (x : Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) :
    milnorMooreBialgHom (UniversalEnvelopingAlgebra.ι ℂ x) = x.1 :=
  TauCeti.LieAlgCat.liftPrimitiveBialgHom_ι LieHom.id x

/-- Surjectivity of `milnorMooreBialgHom` from polynomial generation by primitive elements. -/
theorem milnorMooreBialgHom_surjective : Function.Surjective milnorMooreBialgHom := by
  intro a
  have ha : a ∈ Algebra.adjoin ℂ
      (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Set HAdjInsert) := by
    rw [prop_adjoin_primitive_eq_top]; trivial
  have hle : Algebra.adjoin ℂ
      (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert : Set HAdjInsert) ≤
      AlgHom.range milnorMooreBialgHom.toAlgHom := by
    rw [Algebra.adjoin_le_iff]
    intro p hp
    exact ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨p, hp⟩, milnorMooreBialgHom_ι ⟨p, hp⟩⟩
  exact hle ha

private lemma list_sum_single_eq_of_toMultiset {α : Type*} (d : α →₀ ℕ) (l : List α)
    (hl : (l : Multiset α) = d.toMultiset) :
    ∑ k : Fin l.length, Finsupp.single l[k] 1 = d := by
  classical
  ext c
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  have hcnt : (Finset.univ.filter fun k : Fin l.length ↦ l[k] = c).card = l.count c := by
    rw [List.count_eq_length_filter]
    have hmap : l.filter (fun x ↦ x == c) =
        ((List.finRange l.length).filter (fun k ↦ l[k] == c)).map fun k ↦ l[k] := by
      conv_lhs => rw [← List.ofFn_getElem (xs := l)]
      rw [List.ofFn_eq_map, List.filter_map]; rfl
    rw [hmap, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext k
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ, beq_iff_eq]
  rw [hcnt, ← Multiset.coe_count, hl, Finsupp.count_toMultiset]

private lemma mvPolynomial_monomial_one_eq_prod_X {α : Type*} (d : α →₀ ℕ) (l : List α)
    (hl : (l : Multiset α) = d.toMultiset) :
    (MvPolynomial.monomial d (1 : ℂ) : MvPolynomial α ℂ) =
      ∏ k : Fin l.length, MvPolynomial.X l[k] := by
  conv_lhs => rw [← list_sum_single_eq_of_toMultiset d l hl]
  rw [MvPolynomial.monomial_sum_one]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

private lemma comp_pbw_symm_eq_symmPrimMap :
    milnorMooreBialgHom.toAlgHom.toLinearMap ∘ₗ
        (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv ℂ
          (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert)).toLinearMap ∘ₗ
        (SymmetricAlgebra.equivMvPolynomial connPrimBasis).symm.toAlgHom.toLinearMap =
      Bialgebra.symmPrimMap (K := ℂ) (fun c ↦ (connPrimBasis c).1) := by
  apply (MvPolynomial.basisMonomials ConnClass ℂ).ext
  intro d
  obtain ⟨l, hl⟩ := Quotient.exists_rep d.toMultiset
  change (l : Multiset ConnClass) = d.toMultiset at hl
  have hm : MvPolynomial.basisMonomials ConnClass ℂ d = MvPolynomial.monomial d (1 : ℂ) := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [hm, Bialgebra.symmPrimMap_monomial, one_smul, ← hl, Bialgebra.symmMultisetProd_coe,
    Bialgebra.symmListProd_def]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
  rw [mvPolynomial_monomial_one_eq_prod_X d l hl, map_prod]
  simp_rw [SymmetricAlgebra.equivMvPolynomial_symm_X]
  rw [LinearEquiv.coe_toLinearMap,
    TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv_prod_ι ℂ _ l.length
      (fun k ↦ connPrimBasis l[k])]
  rw [map_smul, map_sum]
  have hrat : algebraMap ℚ ℂ (l.length.factorial : ℚ)⁻¹ = ((l.length.factorial : ℂ)⁻¹) := by
    rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  rw [hrat]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change milnorMooreBialgHom.toAlgHom
      (List.ofFn fun j ↦ UniversalEnvelopingAlgebra.ι ℂ (connPrimBasis l[σ j])).prod = _
  rw [map_list_prod]
  congr 1
  rw [List.map_ofFn]
  exact List.ext_getElem (by simp only [List.length_ofFn]) fun i hi₁ _ ↦ by
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact milnorMooreBialgHom_ι _

/-- Injectivity of `milnorMooreBialgHom` proved unconditionally from PBW symmetrization and
`Bialgebra.injective_symmPrimMap` over `ℂ`. -/
theorem milnorMooreBialgHom_injective : Function.Injective milnorMooreBialgHom := by
  have hprim : ∀ c : ConnClass, Bialgebra.IsPrimitiveElem ℂ (connPrimBasis c).1 :=
    fun c ↦ Bialgebra.mem_primitiveLieSubalgebra.mp (connPrimBasis c).2
  have hfun : (fun c : ConnClass ↦ (connPrimBasis c).1) = fun c : ConnClass ↦ hadjInsertBasis c.1 :=
    funext fun c ↦ by simp [connPrimBasis_apply, hadjInsertBasis_apply]
  have hli : LinearIndependent ℂ (fun c : ConnClass ↦ (connPrimBasis c).1) := by
    rw [hfun]
    exact hadjInsertBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hinjComp : Function.Injective
      (milnorMooreBialgHom.toAlgHom.toLinearMap ∘ₗ
        (TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv ℂ
          (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert)).toLinearMap ∘ₗ
        (SymmetricAlgebra.equivMvPolynomial connPrimBasis).symm.toAlgHom.toLinearMap) := by
    rw [comp_pbw_symm_eq_symmPrimMap]
    exact Bialgebra.injective_symmPrimMap hprim hli
  let e1 := SymmetricAlgebra.equivMvPolynomial connPrimBasis
  let e2 := TauCeti.UniversalEnvelopingAlgebra.pbwSymmetrizationEquiv ℂ
    (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert)
  intro u v huv
  let p := e1 (e2.symm u)
  let q := e1 (e2.symm v)
  have hpu : e2 (e1.symm p) = u := by
    dsimp only [p]; rw [e1.symm_apply_apply, e2.apply_symm_apply]
  have hqv : e2 (e1.symm q) = v := by
    dsimp only [q]; rw [e1.symm_apply_apply, e2.apply_symm_apply]
  have hpq : p = q := hinjComp (by
    change milnorMooreBialgHom (e2 (e1.symm p)) = milnorMooreBialgHom (e2 (e1.symm q))
    rw [hpu, hqv, huv])
  rw [← hpu, ← hqv, hpq]

/-- **Cartier–Milnor–Moore theorem for `HAdjInsert`** (`main.tex` lines 4301–4313):
as a `ℂ`-bialgebra (and hence cocommutative `ℂ`-Hopf algebra), `HAdjInsert` is isomorphic to
the universal enveloping algebra `U(P(HAdjInsert))`. -/
noncomputable def milnorMooreBialgEquiv :
    UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) ≃ₐc[ℂ]
      HAdjInsert :=
  BialgEquiv.ofBijective milnorMooreBialgHom
    ⟨milnorMooreBialgHom_injective, milnorMooreBialgHom_surjective⟩

theorem milnorMooreBialgEquiv_ι (x : Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) :
    milnorMooreBialgEquiv (UniversalEnvelopingAlgebra.ι ℂ x) = x.1 :=
  milnorMooreBialgHom_ι x

/-- `milnorMooreBialgEquiv` intertwines the Hopf antipode of `U(P(HAdjInsert))` with `S₁` on
`HAdjInsert`. -/
theorem milnorMooreBialgEquiv_antipode
    (u : UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert)) :
    milnorMooreBialgEquiv (HopfAlgebra.antipode ℂ u) =
      HopfAlgebra.antipode ℂ (milnorMooreBialgEquiv u) :=
  BialgHom.map_antipode milnorMooreBialgEquiv.toBialgHom u

section DualMilnorMoore

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie-algebra isomorphism `P(HAdjInsert) ≃ₗ⁅ℂ⁆ P(HAdjDual)` induced by `scaledDualBialgEquiv`
(Remark 4.1, `main.tex` lines 4328–4336). -/
noncomputable def scaledDualPrimitiveLieEquiv :
    Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert ≃ₗ⁅ℂ⁆
      Bialgebra.primitiveLieSubalgebra ℂ HAdjDual :=
  LieEquiv.ofBijective (BialgHom.mapPrimitiveLieHom scaledDualBialgEquiv.toBialgHom)
    ⟨fun _ _ h ↦ Subtype.ext (scaledDualBialgEquiv.injective (congrArg Subtype.val h)),
     fun y ↦ ⟨BialgHom.mapPrimitiveLieHom scaledDualBialgEquiv.symm.toBialgHom y,
       Subtype.ext (scaledDualBialgEquiv.apply_symm_apply y.1)⟩⟩

/-- Dual Cartier–Milnor–Moore bialgebra homomorphism `U(P(HAdjDual)) →ₐc[ℂ] HAdjDual`
(Remark 4.1). -/
noncomputable def milnorMooreDualBialgHom :
    UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual) →ₐc[ℂ] HAdjDual :=
  TauCeti.LieAlgCat.liftPrimitiveBialgHom LieHom.id

private lemma milnorMooreDualBialgHom_comp_map :
    milnorMooreDualBialgHom.comp
        (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ scaledDualPrimitiveLieEquiv.toLieHom) =
      scaledDualBialgEquiv.toBialgHom.comp milnorMooreBialgHom := by
  apply BialgHom.coe_toAlgHom_injective
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change milnorMooreDualBialgHom
      ((TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ scaledDualPrimitiveLieEquiv.toLieHom)
        (UniversalEnvelopingAlgebra.ι ℂ x)) =
    scaledDualBialgEquiv (milnorMooreBialgHom (UniversalEnvelopingAlgebra.ι ℂ x))
  rw [TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_ι, milnorMooreDualBialgHom,
    TauCeti.LieAlgCat.liftPrimitiveBialgHom_ι, milnorMooreBialgHom_ι]
  rfl

/-- Cartier–Milnor–Moore `ℂ`-bialgebra (hence Hopf-algebra) equivalence for `HAdjDual`
(`main.tex` lines 4328–4336). -/
noncomputable def milnorMooreDualBialgEquiv :
    UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual) ≃ₐc[ℂ] HAdjDual :=
  BialgEquiv.ofBijective milnorMooreDualBialgHom <| by
    let ψ : UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) →
        UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual) :=
      TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ scaledDualPrimitiveLieEquiv.toLieHom
    let ψInv : UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual) →
        UniversalEnvelopingAlgebra ℂ (Bialgebra.primitiveLieSubalgebra ℂ HAdjInsert) :=
      TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ scaledDualPrimitiveLieEquiv.symm.toLieHom
    have hψ_bij : Function.Bijective ψ :=
      Function.bijective_iff_has_inverse.mpr ⟨ψInv,
        fun u ↦ by
          change ((TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ
              scaledDualPrimitiveLieEquiv.symm.toLieHom).comp
            (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ
              scaledDualPrimitiveLieEquiv.toLieHom)) u = u
          rw [← TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp]
          have hid : scaledDualPrimitiveLieEquiv.symm.toLieHom.comp
              scaledDualPrimitiveLieEquiv.toLieHom = LieHom.id := by
            apply LieHom.ext; intro x; simp
          rw [hid, TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id]; rfl,
        fun u ↦ by
          change ((TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ
              scaledDualPrimitiveLieEquiv.toLieHom).comp
            (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℂ
              scaledDualPrimitiveLieEquiv.symm.toLieHom)) u = u
          rw [← TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp]
          have hid : scaledDualPrimitiveLieEquiv.toLieHom.comp
              scaledDualPrimitiveLieEquiv.symm.toLieHom = LieHom.id := by
            apply LieHom.ext; intro x; simp
          rw [hid, TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id]; rfl⟩
    have hcomp_bij : Function.Bijective (fun u ↦ milnorMooreDualBialgHom (ψ u)) := by
      have heq : (fun u ↦ milnorMooreDualBialgHom (ψ u)) =
          fun u ↦ scaledDualBialgEquiv (milnorMooreBialgHom u) :=
        funext fun u ↦ BialgHom.congr_fun milnorMooreDualBialgHom_comp_map u
      rw [heq]
      exact scaledDualBialgEquiv.bijective.comp
        ⟨milnorMooreBialgHom_injective, milnorMooreBialgHom_surjective⟩
    exact ⟨fun u₁ u₂ hu ↦ by
        obtain ⟨x₁, rfl⟩ := hψ_bij.2 u₁
        obtain ⟨x₂, rfl⟩ := hψ_bij.2 u₂
        rw [hcomp_bij.1 hu],
      fun y ↦ let ⟨x, hx⟩ := hcomp_bij.2 y; ⟨ψ x, hx⟩⟩

end DualMilnorMoore

end Papers.arxiv_2309_05009
