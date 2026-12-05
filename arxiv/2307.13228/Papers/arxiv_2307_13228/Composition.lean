module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.DegreesAndBounds
public import PaperLib.ModelTheory.Fraisse.RamseyTransfer
public import Mathlib.ModelTheory.Graph
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import PaperLib.ModelTheory.Semantics.Locality

/-!
# Variations of Rigidity: Compositions of Structures, Wreath Products, and Feferman-Vaught

Formalization of Section 5 setup, Remark 5.1, Proposition 5.2, overlapping-language statement-
discrepancy counterexamples, and syntactic Feferman-Vaught decomposition for `$E$-definable`
disjoint-language compositions (`arXiv:2307.13228v1`, `main.tex:961-1041`).

- Composition & `$E$-definability: `compStructure`, `IsEDefinableComposition`,
  `fst_eq_iff_of_isEDefinableComposition`.
- Proposition 5.2: `instMulActionAut`, `compAutMulEquiv`,
  `natCard_aut_comp_eq`, and empty-fiber counterexample `aut_comp_isEmpty_counterexample`.
- Overlapping-language counterexamples (`main.tex:990-994`):
  `overlap_counterexample_prop52_thm53_thm54_thm56`, `overlap_counterexample_cor55`.
- Syntactic Feferman-Vaught, `dcl`, and rigidity equivalence: `pair_mem_dcl_comp`,
  `fst_mem_dcl_of_mem_dcl_comp`, `snd_mem_dcl_of_mem_dcl_comp`,
  `isSemanticallyRigidOver_comp_iff`, `isSyntacticallyRigidOver_comp_iff`, `isRigidOver_comp_iff`,
  `sameTypeOver_comp_empty_iff`.
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal
open scoped PaperLib.FirstOrder.Language.AutGroup

/-! ### 1. Disjoint-Language Composition `M[N]` and `$E$-Definability -/

section CompositionDefs

universe u₁ v₁ u₂ v₂ w₁ w₂
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}

/-- Canonical composition structure `M[N]` on `M × N` over `L₁.sum L₂`. -/
@[instance_reducible]
scoped instance compStructure [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] : (L₁.sum L₂).Structure (M × N) where
  funMap f := isEmptyElim f
  RelMap
    | .inl R, u => Structure.RelMap R (fun i ↦ (u i).1)
    | .inr R, u => (∀ i j, (u i).1 = (u j).1) ∧ Structure.RelMap R (fun i ↦ (u i).2)

open scoped Papers.arxiv_2307_13228

@[scoped simp] theorem compStructure_relMap_inl [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {n : ℕ} (R : L₁.Relations n) (u : Fin n → M × N) :
    Structure.RelMap (L := L₁.sum L₂) (Sum.inl R) u ↔
      Structure.RelMap R (fun i ↦ (u i).1) := Iff.rfl

@[scoped simp] theorem compStructure_relMap_inr [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {n : ℕ} (R : L₂.Relations n) (u : Fin n → M × N) :
    Structure.RelMap (L := L₁.sum L₂) (Sum.inr R) u ↔
      (∀ i j, (u i).1 = (u j).1) ∧ Structure.RelMap R (fun i ↦ (u i).2) := Iff.rfl

variable (L₁ L₂ M N) in
/-- A composition `M[N]` is *`$E$-definable`* if `(p, q) ↦ p.1 = q.1` is `∅`-definable in
`M[N]`. -/
@[expose] def IsEDefinableComposition [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] : Prop :=
  (∅ : Set (M × N)).Definable (L₁.sum L₂) {v : Fin 2 → M × N | (v 0).1 = (v 1).1}

theorem isEDefinableComposition_def [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] : IsEDefinableComposition L₁ L₂ M N =
      (∅ : Set (M × N)).Definable (L₁.sum L₂) {v : Fin 2 → M × N | (v 0).1 = (v 1).1} := rfl

@[grind =] theorem isEDefinableComposition_iff [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] : IsEDefinableComposition L₁ L₂ M N ↔
      (∅ : Set (M × N)).Definable (L₁.sum L₂) {v : Fin 2 → M × N | (v 0).1 = (v 1).1} := Iff.rfl

/-- `IsEDefinableComposition` holds iff a parameter-free binary formula defines `p.1 = q.1`. -/
theorem isEDefinableComposition_iff_exists_formula [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] : IsEDefinableComposition L₁ L₂ M N ↔
      ∃ φ : (L₁.sum L₂).Formula (Fin 2), ∀ p q : M × N, φ.Realize ![p, q] ↔ p.1 = q.1 := by
  rw [isEDefinableComposition_iff, Set.empty_definable_iff]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun p q ↦ by simpa [Set.mem_ofPred_eq] using
    (Set.ext_iff.mp hφ ![p, q]).symm⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Set.ext fun v ↦ ?_⟩⟩
  have hv : ![v 0, v 1] = v := funext fun i ↦ by fin_cases i <;> rfl
  simpa [Set.mem_ofPred_eq, hv] using (hφ (v 0) (v 1)).symm

/-- Automorphisms of an `$E$-definable` composition preserve equality of first coordinates. -/
theorem fst_eq_iff_of_isEDefinableComposition [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (p q : M × N) : (f p).1 = (f q).1 ↔ p.1 = q.1 := by
  simpa using PaperLib.FirstOrder.Language.Equiv.mem_of_empty_definable hE f ![p, q]

end CompositionDefs

/-! ### 2. Proposition 5.2: Automorphism Group as a Permutation Wreath Product -/

section Prop52

universe u₁ v₁ u₂ v₂ w₁ w₂
open scoped Papers.arxiv_2307_13228

/-- Canonical action of `M ≃[L] M` on `M` by evaluation. -/
scoped instance instMulActionAut {L : Language.{u₁, v₁}} {M : Type w₁} [L.Structure M] :
    MulAction (M ≃[L] M) M where
  smul f x := f x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[scoped simp] theorem aut_smul_eq {L : Language.{u₁, v₁}} {M : Type w₁} [L.Structure M]
    (f : M ≃[L] M) (x : M) : f • x = f x := rfl

section Iso
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}
  [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M] [L₂.Structure N]

private noncomputable def topPermOfAut [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) : _root_.Equiv.Perm M :=
  let y₀ : N := Classical.arbitrary N
  { toFun := fun x ↦ (f (x, y₀)).1, invFun := fun x ↦ (f.symm (x, y₀)).1
    left_inv := fun x ↦ by simpa using ((fst_eq_iff_of_isEDefinableComposition hE f.symm
      (f (x, y₀)) ((f (x, y₀)).1, y₀)).mpr rfl).symm
    right_inv := fun x ↦ by simpa using ((fst_eq_iff_of_isEDefinableComposition hE f
      (f.symm (x, y₀)) ((f.symm (x, y₀)).1, y₀)).mpr rfl).symm }

private lemma topPermOfAut_spec [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (x : M) (y : N) : (f (x, y)).1 = topPermOfAut hE f x :=
  (fst_eq_iff_of_isEDefinableComposition hE f (x, y) (x, Classical.arbitrary N)).mpr rfl

private lemma topPermOfAut_symm_spec [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (x : M) (y : N) :
    (f.symm (x, y)).1 = (topPermOfAut hE f).symm x :=
  (fst_eq_iff_of_isEDefinableComposition hE f.symm (x, y) (x, Classical.arbitrary N)).mpr rfl

private noncomputable def topAutOfAut [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) : M ≃[L₁] M :=
  { toEquiv := topPermOfAut hE f, map_fun' := fun fn ↦ isEmptyElim fn
    map_rel' := fun {n} R u ↦ by
      simpa [compStructure_relMap_inl, topPermOfAut_spec hE f, Function.comp_def] using
        f.map_rel (Sum.inl R : (L₁.sum L₂).Relations n) (fun i ↦ (u i, Classical.arbitrary N)) }

private noncomputable def fiberAutOfAut [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (x : M) : N ≃[L₂] N :=
  { toFun := fun y ↦ (f ((topPermOfAut hE f).symm x, y)).2, invFun := fun y ↦ (f.symm (x, y)).2
    left_inv := fun y ↦ by
      have hp : (x, (f ((topPermOfAut hE f).symm x, y)).2) = f ((topPermOfAut hE f).symm x, y) :=
        Prod.ext (by rw [topPermOfAut_spec hE f, _root_.Equiv.apply_symm_apply]) rfl
      dsimp only; rw [hp, f.symm_apply_apply]
    right_inv := fun y ↦ by
      have hp : ((topPermOfAut hE f).symm x, (f.symm (x, y)).2) = f.symm (x, y) :=
        Prod.ext (topPermOfAut_symm_spec hE f x y).symm rfl
      dsimp only; rw [hp, f.apply_symm_apply]
    map_fun' := fun fn ↦ isEmptyElim fn
    map_rel' := fun {n} R v ↦ by
      have hrel := f.map_rel (Sum.inr R : (L₁.sum L₂).Relations n)
        (fun i ↦ ((topPermOfAut hE f).symm x, v i))
      simp only [compStructure_relMap_inr, Function.comp_apply] at hrel
      exact ⟨fun h ↦ (hrel.mp ⟨fun _ _ ↦ by simp only [topPermOfAut_spec hE f], h⟩).2,
        fun h ↦ (hrel.mpr ⟨fun _ _ ↦ trivial, h⟩).2⟩ }

private def autOfWreath (w : TauCeti.PermutationWreathProduct (N ≃[L₂] N) (M ≃[L₁] M) M) :
    (M × N) ≃[L₁.sum L₂] (M × N) :=
  { toFun := fun p ↦ (w.right p.1, w.left (w.right p.1) p.2)
    invFun := fun p ↦ (w.right.symm p.1, (w.left p.1).symm p.2)
    left_inv := fun p ↦ by simp, right_inv := fun p ↦ by simp, map_fun' := fun fn ↦ isEmptyElim fn
    map_rel' := fun {n} R u ↦ by
      rcases R with R₁ | R₂; · exact w.right.map_rel R₁ (fun i ↦ (u i).1)
      simp only [compStructure_relMap_inr, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]
      refine and_congr_right fun hall ↦ ?_
      by_cases hn : IsEmpty (Fin n)
      · rw [show (fun i ↦ w.left (w.right (u i).1) (u i).2) = fun i ↦ (u i).2 from
          funext fun i ↦ (hn.false i).elim]
      · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
        rw [show (fun i ↦ w.left (w.right (u i).1) (u i).2) =
            fun i ↦ w.left (w.right (u i₀).1) (u i).2 from funext fun i ↦ (by rw [hall i i₀])]
        exact (w.left (w.right (u i₀).1)).map_rel R₂ (fun i ↦ (u i).2) }

/-- For an `$E$-definable` disjoint-language composition `M[N]` with `N` nonempty,
`Aut(M[N]) ≃* Aut(N) ≀ Aut(M)`. -/
noncomputable def compAutMulEquiv [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    ((M × N) ≃[L₁.sum L₂] (M × N)) ≃*
      TauCeti.PermutationWreathProduct (N ≃[L₂] N) (M ≃[L₁] M) M where
  toFun f := ⟨fiberAutOfAut hE f, topAutOfAut hE f⟩
  invFun := autOfWreath
  left_inv f := by
    ext p; · exact (topPermOfAut_spec hE f p.1 p.2).symm
    · change (f ((topPermOfAut hE f).symm (topPermOfAut hE f p.1), p.2)).2 = (f p).2
      rw [_root_.Equiv.symm_apply_apply]
  right_inv w := by
    have htop : topPermOfAut hE (autOfWreath w) = w.right.toEquiv := _root_.Equiv.ext fun x ↦ by
      rw [← topPermOfAut_spec hE (autOfWreath w) x (Classical.arbitrary N)]; rfl
    apply SemidirectProduct.ext
    · funext x; ext y
      change (autOfWreath w ((topPermOfAut hE (autOfWreath w)).symm x, y)).2 = w.left x y
      rw [htop]; change w.left (w.right (w.right.symm x)) y = w.left x y; simp
    · ext x; exact congrFun (congrArg DFunLike.coe htop) x
  map_mul' f g := by
    apply SemidirectProduct.ext
    · funext x; ext y; dsimp [fiberAutOfAut, topAutOfAut]
      have hfg : (topPermOfAut hE (f * g)).symm x =
          (topPermOfAut hE g).symm ((topPermOfAut hE f).symm x) :=
        (topPermOfAut hE (f * g)).injective (by
          rw [_root_.Equiv.apply_symm_apply, ← topPermOfAut_spec hE (f * g) _ y,
            PaperLib.FirstOrder.Language.Equiv.mul_apply,
            topPermOfAut_spec hE f, topPermOfAut_spec hE g,
            _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply])
      have hprod : g ((topPermOfAut hE g).symm ((topPermOfAut hE f).symm x), y) =
          ((topPermOfAut hE f).symm x,
            (g ((topPermOfAut hE g).symm ((topPermOfAut hE f).symm x), y)).2) :=
        Prod.ext (by rw [topPermOfAut_spec hE g, _root_.Equiv.apply_symm_apply]) rfl
      change ((f * g) ((topPermOfAut hE (f * g)).symm x, y)).2 =
        (f ((topPermOfAut hE f).symm x,
          (g ((topPermOfAut hE g).symm ((topPermOfAut hE f)⁻¹ • x), y)).2)).2
      rw [hfg, PaperLib.FirstOrder.Language.Equiv.mul_apply, hprod]; rfl
    · ext x; change topPermOfAut hE (f * g) x = (topPermOfAut hE f * topPermOfAut hE g) x
      rw [← topPermOfAut_spec hE (f * g) x (Classical.arbitrary N),
        PaperLib.FirstOrder.Language.Equiv.mul_apply,
        _root_.Equiv.Perm.mul_apply, topPermOfAut_spec hE f, topPermOfAut_spec hE g]

@[simp] theorem compAutMulEquiv_apply_right [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (x : M) :
    (compAutMulEquiv hE f).right x = (f (x, Classical.arbitrary N)).1 := by rfl

theorem compAutMulEquiv_apply_left_def [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (f : (M × N) ≃[L₁.sum L₂] (M × N)) (x : M) (y : N) :
    (compAutMulEquiv hE f).left x y = (f (((compAutMulEquiv hE f).right).symm x, y)).2 := by rfl

@[simp] theorem compAutMulEquiv_symm_apply [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N)
    (w : TauCeti.PermutationWreathProduct (N ≃[L₂] N) (M ≃[L₁] M) M) (p : M × N) :
    (compAutMulEquiv hE).symm w p = (w.right p.1, w.left (w.right p.1) p.2) := by rfl

/-- Cardinality formula for `Aut(M[N])` when `M` is finite and `N` is nonempty. -/
theorem natCard_aut_comp_eq [Finite M] [Nonempty N] (hE : IsEDefinableComposition L₁ L₂ M N) :
    Nat.card ((M × N) ≃[L₁.sum L₂] (M × N)) =
      Nat.card (N ≃[L₂] N) ^ Nat.card M * Nat.card (M ≃[L₁] M) := by
  rw [Nat.card_congr (compAutMulEquiv hE).toEquiv, TauCeti.PermutationWreathProduct.card]
end Iso

/-- Empty-fiber boundary counterexample: for `M = Fin 2` and `N = Empty` over `Language.empty`,
`M[N]` is `$E$-definable`, yet `#Aut(M[N]) = 1 ≠ 2 = #Aut(M) ≀ Aut(N)`. -/
theorem aut_comp_isEmpty_counterexample :
    let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
    let _ : Language.empty.Structure Empty := Language.emptyStructure
    IsEDefinableComposition Language.empty Language.empty (Fin 2) Empty ∧
      Nat.card ((Fin 2 × Empty) ≃[Language.empty.sum Language.empty] (Fin 2 × Empty)) = 1 ∧
      Nat.card (TauCeti.PermutationWreathProduct
        (Empty ≃[Language.empty] Empty) (Fin 2 ≃[Language.empty] Fin 2) (Fin 2)) = 2 := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  let _ : Language.empty.Structure Empty := Language.emptyStructure
  have : Subsingleton ((Fin 2 × Empty) ≃[Language.empty.sum Language.empty] (Fin 2 × Empty)) :=
    ⟨fun _ _ ↦ FirstOrder.Language.Equiv.ext fun p ↦ p.2.elim⟩
  have : Subsingleton (Empty ≃[Language.empty] Empty) :=
    ⟨fun _ _ ↦ FirstOrder.Language.Equiv.ext fun e ↦ e.elim⟩
  have eM : (Fin 2 ≃[Language.empty] Fin 2) ≃ _root_.Equiv.Perm (Fin 2) :=
    ⟨fun f ↦ f.toEquiv, fun σ ↦ ⟨σ, fun fn ↦ Empty.elim fn, fun r ↦ Empty.elim r⟩,
      fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨Set.empty_definable_iff.mpr ⟨⊥, Set.ext fun v ↦ (v 0).2.elim⟩, Nat.card_unique, ?_⟩
  rw [TauCeti.PermutationWreathProduct.card, Nat.card_unique, one_pow, one_mul, Nat.card_congr eM,
    Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

end Prop52

/-! ### 3. Overlapping-Language Counterexamples (Errata for Prop 5.2, Thms 5.3-5.6, Cor 5.5) -/

section OverlapCounterexamples
open scoped Papers.arxiv_2307_13228

/-- Binary relational structure on `X` in `Language.graph` induced by `R : X → X → Prop`. -/
@[expose, instance_reducible] def binRelStructure {X : Type*} (R : X → X → Prop) :
    Language.graph.Structure X where
  RelMap | .adj, u => R (u 0) (u 1)

/-- Two-binary-relation structure on `X` in `Language.graph.sum Language.graph`. -/
@[expose, instance_reducible] def sumBinRelStructure {X : Type*} (R₁ R₂ : X → X → Prop) :
    (Language.graph.sum Language.graph).Structure X where
  funMap fn := Sum.rec Empty.elim Empty.elim fn
  RelMap
    | .inl .adj, u => R₁ (u 0) (u 1)
    | .inr .adj, u => R₂ (u 0) (u 1)

/-- Overlapping-language composition structure `M[N]` in `Language.graph.sum Language.graph` when
the second binary relation symbol is shared by `M` and `N`, while the first interprets `E` on `M`.
-/
@[expose, instance_reducible] def overlapCompStructure {M N : Type*} (EM RM : M → M → Prop)
    (RN : N → N → Prop) : (Language.graph.sum Language.graph).Structure (M × N) :=
  sumBinRelStructure (fun p q ↦ EM p.1 q.1) (fun p q ↦ RM p.1 q.1 ∨ (p.1 = q.1 ∧ RN p.2 q.2))

/-- `$E$-definability` of `overlapCompStructure`. -/
@[expose] def IsEDefinableOverlapComposition {M N : Type*} (EM RM : M → M → Prop)
    (RN : N → N → Prop) : Prop :=
  let _ : (Language.graph.sum Language.graph).Structure (M × N) := overlapCompStructure EM RM RN
  (∅ : Set (M × N)).Definable (Language.graph.sum Language.graph)
    {v : Fin 2 → M × N | (v 0).1 = (v 1).1}

private def mkSumBinRelAut {X : Type*} {R₁ R₂ : X → X → Prop} (σ : _root_.Equiv.Perm X)
    (h₁ : ∀ x y, R₁ (σ x) (σ y) ↔ R₁ x y) (h₂ : ∀ x y, R₂ (σ x) (σ y) ↔ R₂ x y) :
    @Equiv (Language.graph.sum Language.graph) X X
      (sumBinRelStructure R₁ R₂) (sumBinRelStructure R₁ R₂) :=
  let _ : (Language.graph.sum Language.graph).Structure X := sumBinRelStructure R₁ R₂
  ⟨σ, fun | .inl e | .inr e => Empty.elim e, fun {n} r u ↦ match n, r with
    | 2, .inl .adj => h₁ (u 0) (u 1) | 2, .inr .adj => h₂ (u 0) (u 1)⟩

private lemma degForallSem_eq_of_card_sub_one {L : Language.{0, 0}} {X : Type} [L.Structure X]
    [Finite X] {k : ℕ} (hcard : Nat.card X - 1 = k)
    (hnot : ∀ m < k, ¬ IsNRigid L X .forallQ .sem m) : degForallSem L X = k := by
  have hle : rigidityDeg L X .forallQ .sem ≤ (k : ℕ∞) :=
    hcard ▸ rigidityDeg_le_card_sub_one .forallQ .sem
  rw [degForallSem_eq, rigidityDeg_eq_nat_iff]
  refine ⟨isNRigid_of_rigidityDeg_eq_nat (le_antisymm hle (by
    rw [rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
    exact hnot m (by exact_mod_cast hlt) hm)), hnot⟩

private lemma deg4_eq_zero_of_semRigid_empty {L : Language.{0, 0}} {X : Type} [L.Structure X]
    [Finite X] (hrig : IsSemanticallyRigidOver L X ∅) : deg4 L X = (0, 0, 0, 0) := by
  have h0 : degForallSem L X = 0 := by
    rw [degForallSem_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem]; exact hrig
  have h0' : degExistsSem L X = 0 := by
    rw [degExistsSem_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem]; exact hrig
  simp [deg4_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq, ← degForallSem_eq,
    h0, h0']

private lemma deg4_fin2_eq_univ :
    let _ : (Language.graph.sum Language.graph).Structure (Fin 2) :=
      sumBinRelStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
    deg4 (Language.graph.sum Language.graph) (Fin 2) = (1, 1, 1, 1) ∧
      Nat.card (Fin 2 ≃[Language.graph.sum Language.graph] Fin 2) = 2 := by
  let _ : (Language.graph.sum Language.graph).Structure (Fin 2) :=
    sumBinRelStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
  let mkAut (σ : _root_.Equiv.Perm (Fin 2)) :
      Fin 2 ≃[Language.graph.sum Language.graph] Fin 2 :=
    mkSumBinRelAut σ (fun _ _ ↦ σ.apply_eq_iff_eq) (fun _ _ ↦ Iff.rfl)
  have hnot0 : ¬ IsSemanticallyRigidOver (Language.graph.sum Language.graph) (Fin 2) ∅ :=
    fun h ↦ absurd ((rfl : mkAut (_root_.Equiv.swap 0 1) 0 = 1).symm.trans
      (isSemanticallyRigidOver_iff.mp h (mkAut (_root_.Equiv.swap 0 1)) (by simp) 0)) (by decide)
  have hrig1 (a : Fin 2) :
      IsSemanticallyRigidOver (Language.graph.sum Language.graph) (Fin 2) {a} := by
    rw [isSemanticallyRigidOver_iff]; intro f hf x
    have ha : f a = a := hf a rfl; by_cases hxa : x = a; · exact hxa ▸ ha
    have hfx : f x ≠ a := fun hfa ↦ hxa (f.injective (hfa.trans ha.symm))
    fin_cases a <;> fin_cases x <;> (rcases h : f _ with ⟨v, hv⟩; omega)
  have hEx : degExistsSem (Language.graph.sum Language.graph) (Fin 2) = 1 := by
    rw [degExistsSem_eq, ← Nat.cast_one, rigidityDeg_eq_nat_iff]
    refine ⟨(isNRigid_existsQ .sem 1).mpr ⟨{0}, by simp, by simpa using hrig1 0⟩,
      fun n' hn' hr ↦ ?_⟩
    obtain rfl : n' = 0 := by omega
    obtain ⟨A, hA, hAr⟩ := (isNRigid_existsQ .sem 0).mp hr
    rw [Set.encard_eq_zero.mp hA] at hAr; exact hnot0 (by simpa using hAr)
  have hFa : degForallSem (Language.graph.sum Language.graph) (Fin 2) = 1 :=
    degForallSem_eq_of_card_sub_one (by rw [Nat.card_eq_fintype_card]; decide) fun m hm hr ↦ by
      obtain rfl : m = 0 := by omega
      exact hnot0 (by simpa using (isNRigid_forallQ .sem 0).mp hr ∅ (by simp))
  have ePerm : (Fin 2 ≃[Language.graph.sum Language.graph] Fin 2) ≃ _root_.Equiv.Perm (Fin 2) :=
    ⟨fun f ↦ f.toEquiv, mkAut, fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨by simp [deg4_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq,
      ← degForallSem_eq, hEx, hFa], ?_⟩
  rw [Nat.card_congr ePerm, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

private lemma deg4_fin2_lt :
    let _ : Language.graph.Structure (Fin 2) :=
      binRelStructure (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    deg4 Language.graph (Fin 2) = (0, 0, 0, 0) ∧ Nat.card (Fin 2 ≃[Language.graph] Fin 2) = 1 := by
  let _ : Language.graph.Structure (Fin 2) := binRelStructure (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
  have hrig0 : IsSemanticallyRigidOver Language.graph (Fin 2) ∅ := by
    rw [isSemanticallyRigidOver_iff]; intro f _ x
    have h01 := (f.map_rel (L := Language.graph) (n := 2) Language.adj ![0, 1] :
      (f 0 = 0 ∧ f 1 = 1) ↔ ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1)).mpr ⟨rfl, rfl⟩
    fin_cases x <;> [exact h01.1; exact h01.2]
  have : Subsingleton (Fin 2 ≃[Language.graph] Fin 2) := ⟨fun f g ↦ FirstOrder.Language.Equiv.ext
    fun x ↦ (isSemanticallyRigidOver_iff.mp hrig0 f (by simp) x).trans
      (isSemanticallyRigidOver_iff.mp hrig0 g (by simp) x).symm⟩
  exact ⟨deg4_eq_zero_of_semRigid_empty hrig0, Nat.card_unique⟩

private lemma not_semRigid_overlap_fin2_of_miss_fiber {A : Set (Fin 2 × Fin 2)} {x₀ : Fin 2}
    (hmiss : ∀ y : Fin 2, (x₀, y) ∉ A) :
    let _ : (Language.graph.sum Language.graph).Structure (Fin 2 × Fin 2) :=
      overlapCompStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    ¬ IsSemanticallyRigidOver (Language.graph.sum Language.graph) (Fin 2 × Fin 2) A := by
  intro _ hrig
  let sw := mkSumBinRelAut (R₁ := fun p q : Fin 2 × Fin 2 ↦ p.1 = q.1)
    (R₂ := fun p q ↦ True ∨ (p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1)) (_root_.Equiv.swap (x₀, 0) (x₀, 1))
    (fun p q ↦ by fin_cases x₀ <;> fin_cases p <;> fin_cases q <;> decide) (fun _ _ ↦ by simp)
  have hfix : ∀ a ∈ A, sw a = a := fun a ha ↦ _root_.Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hmiss 0 (h ▸ ha)) (fun h ↦ hmiss 1 (h ▸ ha))
  have h10 : (1 : Fin 2) = 0 := congrArg Prod.snd
    ((_root_.Equiv.swap_apply_left (x₀, 0) (x₀, 1)).symm.trans
      (isSemanticallyRigidOver_iff.mp hrig sw hfix (x₀, 0)))
  exact absurd h10 (by decide)

private lemma overlap_fin2_props :
    let _ : (Language.graph.sum Language.graph).Structure (Fin 2 × Fin 2) :=
      overlapCompStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    Nat.card ((Fin 2 × Fin 2) ≃[Language.graph.sum Language.graph] (Fin 2 × Fin 2)) = 8 ∧
      degExistsSem (Language.graph.sum Language.graph) (Fin 2 × Fin 2) = 2 ∧
      degExistsSynt (Language.graph.sum Language.graph) (Fin 2 × Fin 2) = 2 ∧
      degForallSem (Language.graph.sum Language.graph) (Fin 2 × Fin 2) = 3 := by
  let _ : (Language.graph.sum Language.graph).Structure (Fin 2 × Fin 2) :=
    overlapCompStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
      (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
  have hcard : Nat.card ((Fin 2 × Fin 2) ≃[Language.graph.sum Language.graph] (Fin 2 × Fin 2)) =
      8 := by
    let P (g : Fin 2 × Fin 2 → Fin 2 × Fin 2) : Prop :=
      Function.Bijective g ∧ ∀ p q : Fin 2 × Fin 2, (g p).1 = (g q).1 ↔ p.1 = q.1
    have eAut : ((Fin 2 × Fin 2) ≃[Language.graph.sum Language.graph] (Fin 2 × Fin 2)) ≃
        {g : Fin 2 × Fin 2 → Fin 2 × Fin 2 // P g} :=
      ⟨fun f ↦ ⟨f, f.bijective, fun p q ↦ f.map_rel (L := Language.graph.sum Language.graph)
          (n := 2) (Sum.inl Language.adj : (Language.graph.sum Language.graph).Relations 2)
          ![p, q]⟩,
        fun g ↦ mkSumBinRelAut (_root_.Equiv.ofBijective g.1 g.2.1) g.2.2 (fun _ _ ↦ by simp),
        fun _ ↦ FirstOrder.Language.Equiv.ext fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
    rw [Nat.card_congr eAut, @Nat.card_eq_fintype_card _ (Subtype.fintype P)]; decide
  have hnot_lt2 (A : Set (Fin 2 × Fin 2)) (hA : A.encard < 2) :
      ¬ IsSemanticallyRigidOver (Language.graph.sum Language.graph) (Fin 2 × Fin 2) A := by
    by_cases h0 : ∃ y : Fin 2, (0, y) ∈ A
    · obtain ⟨y₀, hy₀⟩ := h0
      refine not_semRigid_overlap_fin2_of_miss_fiber (x₀ := 1) fun y₁ hy₁ ↦ ?_
      have hne : ((0 : Fin 2), y₀) ≠ ((1 : Fin 2), y₁) := fun h ↦ by
        have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst h; exact absurd h01 (by decide)
      exact not_lt_of_ge ((Set.encard_pair hne) ▸ Set.encard_le_encard (Set.insert_subset hy₀
        (Set.singleton_subset_iff.mpr hy₁))) hA
    · push Not at h0; exact not_semRigid_overlap_fin2_of_miss_fiber (x₀ := 0) h0
  have hrig2 : IsSemanticallyRigidOver (Language.graph.sum Language.graph) (Fin 2 × Fin 2)
      ({(0, 0), (1, 0)} : Set (Fin 2 × Fin 2)) := by
    rw [isSemanticallyRigidOver_iff]; intro f hf p
    have h00 := hf (0, 0) (by simp); have h10 := hf (1, 0) (by simp)
    have hrel (q₁ q₂ : Fin 2 × Fin 2) : (f q₁).1 = (f q₂).1 ↔ q₁.1 = q₂.1 :=
      f.map_rel (L := Language.graph.sum Language.graph) (n := 2)
        (Sum.inl Language.adj : (Language.graph.sum Language.graph).Relations 2) ![q₁, q₂]
    have fin2_ne0 {y : Fin 2} (hy : y ≠ 0) : y = 1 := by
      fin_cases y <;> [exact absurd rfl hy; rfl]
    fin_cases p <;> [exact h00; skip; exact h10; skip]
    · have hf1 : (f (0, 1)).1 = 0 := ((hrel (0, 1) (0, 0)).mpr rfl).trans (congrArg Prod.fst h00)
      exact Prod.ext hf1 (fin2_ne0 fun hb0 ↦
        absurd (f.injective ((Prod.ext hf1 hb0).trans h00.symm)) (by decide))
    · have hf1 : (f (1, 1)).1 = 1 := ((hrel (1, 1) (1, 0)).mpr rfl).trans (congrArg Prod.fst h10)
      exact Prod.ext hf1 (fin2_ne0 fun hb0 ↦
        absurd (f.injective ((Prod.ext hf1 hb0).trans h10.symm)) (by decide))
  have hExSem : degExistsSem (Language.graph.sum Language.graph) (Fin 2 × Fin 2) = 2 := by
    rw [degExistsSem_eq]
    exact (rigidityDeg_eq_nat_iff (L := Language.graph.sum Language.graph) (M := Fin 2 × Fin 2)
      (q := .existsQ) (s := .sem) (n := 2)).mpr
      ⟨(isNRigid_existsQ .sem 2).mpr ⟨{(0, 0), (1, 0)}, Set.encard_pair (by decide),
        (isRigidOver_sem _).mpr hrig2⟩, fun n' hn' hr ↦ by
        obtain ⟨A, hA, hAr⟩ := (isNRigid_existsQ .sem n').mp hr
        exact hnot_lt2 A (by rw [hA]; exact_mod_cast hn') ((isRigidOver_sem A).mp hAr)⟩
  have hExSynt : degExistsSynt (Language.graph.sum Language.graph) (Fin 2 × Fin 2) = 2 := by
    rw [degExistsSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq]; exact hExSem
  have hnot_lt3 (k : ℕ) (hk : k < 3) :
      ¬ IsNRigid (Language.graph.sum Language.graph) (Fin 2 × Fin 2) .forallQ .sem k := fun hfa ↦ by
    have hle : (k : ℕ∞) ≤ ({(0, 0), (0, 1)} : Set (Fin 2 × Fin 2)).encard := by
      rw [Set.encard_pair (by decide)]; exact_mod_cast Nat.le_of_lt_succ hk
    obtain ⟨B, hBA, hB⟩ := Set.exists_subset_encard_eq hle
    refine not_semRigid_overlap_fin2_of_miss_fiber (x₀ := 1) (fun y hy ↦ ?_)
      ((isRigidOver_sem B).mp ((isNRigid_forallQ .sem k).mp hfa B hB))
    have hmem := hBA hy; simp at hmem
  exact ⟨hcard, hExSem, hExSynt,
    degForallSem_eq_of_card_sub_one (by rw [Nat.card_eq_fintype_card]; decide) hnot_lt3⟩

/-- Overlapping-language counterexample: when `Σ_M ∩ Σ_N ≠ ∅` via a shared binary relation
symbol, the wreath-product isomorphism and existential/universal composition degree formulas fail
on `Fin 2 × Fin 2` even when `M[N]` is `$E$-definable`. -/
theorem overlap_counterexample_prop52_thm53_thm54_thm56 :
    let instM : (Language.graph.sum Language.graph).Structure (Fin 2) :=
      sumBinRelStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
    let instN : Language.graph.Structure (Fin 2) :=
      binRelStructure (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    let instMN : (Language.graph.sum Language.graph).Structure (Fin 2 × Fin 2) :=
      overlapCompStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    IsEDefinableOverlapComposition (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1) ∧
      @deg4 _ (Fin 2) instM = (1, 1, 1, 1) ∧ @deg4 _ (Fin 2) instN = (0, 0, 0, 0) ∧
      @Nat.card (@Equiv (Language.graph.sum Language.graph) (Fin 2 × Fin 2) (Fin 2 × Fin 2)
        instMN instMN) = 8 ∧
      @Nat.card (TauCeti.PermutationWreathProduct
        (@Equiv Language.graph (Fin 2) (Fin 2) instN instN)
        (@Equiv (Language.graph.sum Language.graph) (Fin 2) (Fin 2) instM instM) (Fin 2)) = 2 ∧
      @degExistsSem _ (Fin 2 × Fin 2) instMN = 2 ∧
      @degExistsSynt _ (Fin 2 × Fin 2) instMN = 2 ∧
      @degForallSem _ (Fin 2 × Fin 2) instMN = 3 := by
  let instM : (Language.graph.sum Language.graph).Structure (Fin 2) :=
    sumBinRelStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
  let instN : Language.graph.Structure (Fin 2) :=
    binRelStructure (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
  let instMN : (Language.graph.sum Language.graph).Structure (Fin 2 × Fin 2) :=
    overlapCompStructure (fun x y : Fin 2 ↦ x = y) (fun _ _ ↦ True)
      (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
  refine ⟨(@Set.empty_definable_iff _ _ instMN _ _).mpr ⟨Relations.formula₂ (L := Language.graph.sum
      Language.graph) (Sum.inl Language.adj : (Language.graph.sum Language.graph).Relations 2)
      (Term.var 0) (Term.var 1), Set.ext fun _ ↦ Iff.rfl⟩, deg4_fin2_eq_univ.1,
    deg4_fin2_lt.1, overlap_fin2_props.1, ?_, overlap_fin2_props.2.1, overlap_fin2_props.2.2.1,
    overlap_fin2_props.2.2.2⟩
  rw [@TauCeti.PermutationWreathProduct.card _
    (@PaperLib.FirstOrder.Language.Equiv.instGroup Language.graph (Fin 2) instN) _
    (@PaperLib.FirstOrder.Language.Equiv.instGroup
      (Language.graph.sum Language.graph) (Fin 2) instM) (Fin 2)
    (@instMulActionAut (Language.graph.sum Language.graph) (Fin 2) instM) _,
    deg4_fin2_lt.2, deg4_fin2_eq_univ.2, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

/-- Overlapping-language counterexample: with a shared binary relation symbol, `M = Unit` and
`N = Fin 2` satisfy `deg4 M = deg4 N = (0, 0, 0, 0)`, yet `degForallSem(M[N]) = 1 ≠ 0`. -/
theorem overlap_counterexample_cor55 :
    let instM : (Language.graph.sum Language.graph).Structure Unit :=
      sumBinRelStructure (fun _ _ : Unit ↦ True) (fun _ _ : Unit ↦ True)
    let instN : Language.graph.Structure (Fin 2) :=
      binRelStructure (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    let instMN : (Language.graph.sum Language.graph).Structure (Unit × Fin 2) :=
      overlapCompStructure (fun _ _ : Unit ↦ True) (fun _ _ : Unit ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
    IsEDefinableOverlapComposition (fun _ _ : Unit ↦ True) (fun _ _ : Unit ↦ True)
        (fun x y : Fin 2 ↦ x = 0 ∧ y = 1) ∧
      @deg4 _ Unit instM = (0, 0, 0, 0) ∧ @deg4 _ (Fin 2) instN = (0, 0, 0, 0) ∧
      @degForallSem _ (Unit × Fin 2) instMN = 1 := by
  let instM : (Language.graph.sum Language.graph).Structure Unit :=
    sumBinRelStructure (fun _ _ : Unit ↦ True) (fun _ _ : Unit ↦ True)
  let instMN : (Language.graph.sum Language.graph).Structure (Unit × Fin 2) :=
    overlapCompStructure (fun _ _ : Unit ↦ True) (fun _ _ : Unit ↦ True)
      (fun x y : Fin 2 ↦ x = 0 ∧ y = 1)
  refine ⟨(@Set.empty_definable_iff _ _ instMN _ _).mpr
      ⟨(⊤ : (Language.graph.sum Language.graph).Formula (Fin 2)),
        Set.ext fun _ ↦ by simp [Set.mem_ofPred_eq]⟩,
    @deg4_eq_zero_of_semRigid_empty _ Unit instM _ (isSemanticallyRigidOver_iff.mpr
      fun _ _ x ↦ Subsingleton.elim _ x), deg4_fin2_lt.1, ?_⟩
  let sw := mkSumBinRelAut (R₁ := fun _ _ : Unit × Fin 2 ↦ True)
    (R₂ := fun p q ↦ True ∨ (p.1 = q.1 ∧ p.2 = 0 ∧ q.2 = 1)) (_root_.Equiv.swap ((), 0) ((), 1))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ by simp)
  have hnot0 : ¬ @IsSemanticallyRigidOver _ (Unit × Fin 2) instMN ∅ := fun h ↦
    absurd (congrArg Prod.snd ((rfl : sw ((), 0) = ((), 1)).symm.trans
      (isSemanticallyRigidOver_iff.mp h sw (by simp) ((), 0))) : (1 : Fin 2) = 0) (by decide)
  exact @degForallSem_eq_of_card_sub_one _ (Unit × Fin 2) instMN _ 1
    (by rw [Nat.card_eq_fintype_card]; decide) fun m hm hfa ↦ by
      obtain rfl : m = 0 := by omega
      exact hnot0 ((isRigidOver_sem ∅).mp ((isNRigid_forallQ .sem 0).mp hfa ∅ (by simp)))
end OverlapCounterexamples

/-! ### 4. Syntactic Feferman-Vaught Decomposition, Definable Closure, and Rigidity -/

section FefermanVaught
universe u₁ v₁ u₂ v₂ w₁ w₂
open scoped Papers.arxiv_2307_13228

section TermAndLifting
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}

private def relTermVar {L : Language.{u₁, v₁}} [L.IsRelational] {γ : Type*} : L.Term γ → γ
  | .var x => x | .func f _ => isEmptyElim f
private lemma relTerm_eq_var {L : Language.{u₁, v₁}} [L.IsRelational] {γ : Type*} (t : L.Term γ) :
    t = Term.var (relTermVar t) := match t with | .var _ => rfl | .func f _ => isEmptyElim f
private lemma comp_snoc_eq {α β : Type*} {n : ℕ} (f : α → β) (xs : Fin n → α) (x : α) :
    f ∘ Fin.snoc xs x = Fin.snoc (f ∘ xs) (f x) := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

private def liftLeftFormula [L₁.IsRelational] [L₂.IsRelational]
    (φE : (L₁.sum L₂).Formula (Fin 2)) {α : Type*} :
    ∀ {n : ℕ}, L₁.BoundedFormula α n → (L₁.sum L₂).BoundedFormula α n
  | _, .falsum => .falsum
  | n, .equal t₁ t₂ => BoundedFormula.relabel (L := L₁.sum L₂) (α := Fin 2) (β := α) (n := n)
      (k := 0) (![relTermVar t₁, relTermVar t₂] : Fin 2 → α ⊕ Fin n) φE
  | _, .rel R ts => Relations.boundedFormula (L := L₁.sum L₂)
      (Sum.inl R : (L₁.sum L₂).Relations _) (fun i ↦ Term.var (relTermVar (ts i)))
  | _, .imp φ₁ φ₂ => (liftLeftFormula φE φ₁).imp (liftLeftFormula φE φ₂)
  | _, .all φ => (liftLeftFormula φE φ).all

private lemma realize_liftLeftFormula [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    {φE : (L₁.sum L₂).Formula (Fin 2)} (hφE : ∀ p q : M × N, φE.Realize ![p, q] ↔ p.1 = q.1)
    {α : Type*} {n : ℕ} (φ : L₁.BoundedFormula α n) (v : α → M × N) (xs : Fin n → M × N) :
    (liftLeftFormula φE φ).Realize v xs ↔ φ.Realize (Prod.fst ∘ v) (Prod.fst ∘ xs) := by
  induction φ with
  | falsum => simp [liftLeftFormula, BoundedFormula.Realize]
  | @equal m t₁ t₂ =>
    dsimp only [liftLeftFormula]; rw [BoundedFormula.realize_relabel]
    rw [show xs ∘ Fin.castAdd 0 = xs from funext fun _ ↦ rfl,
      Subsingleton.elim (xs ∘ Fin.natAdd m) (default : Fin 0 → M × N),
      show Sum.elim v xs ∘ (![relTermVar t₁, relTermVar t₂] : Fin 2 → α ⊕ Fin m) =
        ![Sum.elim v xs (relTermVar t₁), Sum.elim v xs (relTermVar t₂)] from
        funext fun i ↦ by fin_cases i <;> rfl]
    change φE.Realize _ ↔ _; rw [hφE, BoundedFormula.Realize]
    conv_rhs => rw [relTerm_eq_var t₁, relTerm_eq_var t₂]
    simp only [Term.realize_var]; cases relTermVar t₁ <;> cases relTermVar t₂ <;> rfl
  | rel R ts =>
    dsimp only [liftLeftFormula, Relations.boundedFormula]
    change Structure.RelMap (L := L₁.sum L₂) (Sum.inl R)
      (fun i ↦ (Term.var (relTermVar (ts i))).realize (Sum.elim v xs)) ↔ _
    rw [compStructure_relMap_inl]; simp only [Term.realize_var, BoundedFormula.Realize]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i ↦ ?_))
    rw [relTerm_eq_var (ts i), Term.realize_var]; cases relTermVar (ts i) <;> rfl
  | imp _ _ ih₁ ih₂ => simp only [liftLeftFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [liftLeftFormula, BoundedFormula.realize_all, ih, comp_snoc_eq]
    exact ⟨fun h a ↦ let ⟨y₀⟩ := ‹Nonempty N›; h (a, y₀), fun h p ↦ h p.1⟩

private def liftRightIdx {α : Type*} {n : ℕ} : α ⊕ Fin n → (Unit ⊕ α) ⊕ Fin n
  | .inl a => .inl (.inr a) | .inr j => .inr j
private def liftRightFormula [L₁.IsRelational] [L₂.IsRelational]
    (φE : (L₁.sum L₂).Formula (Fin 2)) {α : Type*} :
    ∀ {n : ℕ}, L₂.BoundedFormula α n → (L₁.sum L₂).BoundedFormula (Unit ⊕ α) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    (Term.var (liftRightIdx (relTermVar t₁))).bdEqual (Term.var (liftRightIdx (relTermVar t₂)))
  | _, .rel R ts => Relations.boundedFormula (L := L₁.sum L₂)
      (Sum.inr R : (L₁.sum L₂).Relations _) (fun i ↦ Term.var (liftRightIdx (relTermVar (ts i))))
  | _, .imp θ₁ θ₂ => (liftRightFormula φE θ₁).imp (liftRightFormula φE θ₂)
  | n, .all θ =>
    ((BoundedFormula.relabel (L := L₁.sum L₂) (α := Fin 2) (β := Unit ⊕ α) (n := n + 1) (k := 0)
      (![Sum.inl (Sum.inl ()), Sum.inr (Fin.last n)] : Fin 2 → (Unit ⊕ α) ⊕ Fin (n + 1)) φE).imp
        (liftRightFormula φE θ)).all

private lemma realize_liftRightFormula [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N]
    {φE : (L₁.sum L₂).Formula (Fin 2)} (hφE : ∀ p q : M × N, φE.Realize ![p, q] ↔ p.1 = q.1)
    {α : Type*} {n : ℕ} (θ : L₂.BoundedFormula α n) (p₀ : M × N)
    (v : α → M × N) (hv : ∀ a : α, (v a).1 = p₀.1)
    (xs : Fin n → M × N) (hxs : ∀ j : Fin n, (xs j).1 = p₀.1) :
    (liftRightFormula φE θ).Realize (Sum.elim (fun _ : Unit ↦ p₀) v) xs ↔
      θ.Realize (Prod.snd ∘ v) (Prod.snd ∘ xs) := by
  induction θ with
  | falsum => simp [liftRightFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    have heval (x) : Sum.elim (Sum.elim (fun _ : Unit ↦ p₀) v) xs (liftRightIdx x) =
        (p₀.1, Sum.elim (Prod.snd ∘ v) (Prod.snd ∘ xs) x) := by
      rcases x with a | j <;> [exact Prod.ext (hv a) rfl; exact Prod.ext (hxs j) rfl]
    dsimp only [liftRightFormula]; rw [BoundedFormula.realize_bdEqual]
    simp only [Term.realize_var, heval, Prod.mk.injEq, true_and]
    conv_rhs => rw [relTerm_eq_var t₁, relTerm_eq_var t₂]
    simp [BoundedFormula.Realize]
  | @rel _ l R ts =>
    have heval (x) : Sum.elim (Sum.elim (fun _ : Unit ↦ p₀) v) xs (liftRightIdx x) =
        (p₀.1, Sum.elim (Prod.snd ∘ v) (Prod.snd ∘ xs) x) := by
      rcases x with a | j <;> [exact Prod.ext (hv a) rfl; exact Prod.ext (hxs j) rfl]
    dsimp only [liftRightFormula, Relations.boundedFormula]
    change Structure.RelMap (L := L₁.sum L₂) (Sum.inr R) (fun i ↦ (Term.var (liftRightIdx
      (relTermVar (ts i)))).realize (Sum.elim (Sum.elim (fun _ : Unit ↦ p₀) v) xs)) ↔ _
    rw [compStructure_relMap_inr]; simp only [Term.realize_var, BoundedFormula.Realize,
      heval, and_iff_right (fun _ _ ↦ trivial)]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i ↦ ?_))
    rw [relTerm_eq_var (ts i), Term.realize_var]; rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [liftRightFormula, BoundedFormula.realize_imp, ih₁ xs hxs, ih₂ xs hxs]
  | @all m θ ih =>
    dsimp only [liftRightFormula]; rw [BoundedFormula.realize_all]
    have hsf (q : M × N) : (BoundedFormula.relabel (L := L₁.sum L₂) (α := Fin 2) (β := Unit ⊕ α)
          (n := m + 1) (k := 0) (![Sum.inl (Sum.inl ()), Sum.inr (Fin.last m)]) φE).Realize
          (Sum.elim (fun _ : Unit ↦ p₀) v) (Fin.snoc xs q) ↔ p₀.1 = q.1 := by
      rw [BoundedFormula.realize_relabel,
        show Fin.snoc (α := fun _ ↦ M × N) xs q ∘ Fin.castAdd 0 = Fin.snoc xs q from
          funext fun _ ↦ rfl,
        Subsingleton.elim (Fin.snoc (α := fun _ ↦ M × N) xs q ∘ Fin.natAdd (m + 1))
          (default : Fin 0 → M × N),
        show Sum.elim (Sum.elim (fun _ : Unit ↦ p₀) v) (Fin.snoc xs q) ∘
          (![Sum.inl (Sum.inl ()), Sum.inr (Fin.last m)] : Fin 2 → (Unit ⊕ α) ⊕ Fin (m + 1)) =
          ![p₀, q] from funext fun i ↦ by fin_cases i <;> simp [Fin.snoc_last] ]
      exact hφE p₀ q
    have hsnoc_fst (q : M × N) (hq : q.1 = p₀.1) (j : Fin (m + 1)) :
        (Fin.snoc (α := fun _ ↦ M × N) xs q j).1 = p₀.1 := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> [simpa using hq; simpa using hxs i]
    refine ⟨fun h y ↦ ?_, fun h q ↦ ?_⟩
    · have hbody := (BoundedFormula.realize_imp.mp (h (p₀.1, y))) ((hsf (p₀.1, y)).mpr rfl)
      rwa [ih (Fin.snoc xs (p₀.1, y)) (hsnoc_fst (p₀.1, y) rfl), comp_snoc_eq] at hbody
    · rw [BoundedFormula.realize_imp, hsf q]; intro hq
      rw [ih (Fin.snoc xs q) (hsnoc_fst q hq.symm), comp_snoc_eq]; exact h q.2

/-- **Definable closure composition (upward)**: if `a ∈ L₁.dcl M (Prod.fst '' S)` and
`b ∈ L₂.dcl N {y | (a, y) ∈ S}`, then `(a, b) ∈ (L₁.sum L₂).dcl (M × N) S`. -/
theorem pair_mem_dcl_comp [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (S : Set (M × N)) {a : M} {b : N}
    (ha : a ∈ L₁.dcl M (Prod.fst '' S)) (hb : b ∈ L₂.dcl N {y : N | (a, y) ∈ S}) :
    (a, b) ∈ (L₁.sum L₂).dcl (M × N) S := by
  classical
  obtain ⟨φE, hφE⟩ := (isEDefinableComposition_iff_exists_formula (L₁ := L₁) (L₂ := L₂)
    (M := M) (N := N)).mp hE
  obtain ⟨φ₁, hφ₁⟩ := Set.definable_iff_exists_formula_sum.mp ha
  obtain ⟨φ₂, hφ₂⟩ := Set.definable_iff_exists_formula_sum.mp hb
  let pickS : ↥(Prod.fst '' S) → S :=
    fun z ↦ ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩
  let hIdxR : ↥{y : N | (a, y) ∈ S} ⊕ Fin 1 → S ⊕ Fin 1 :=
    Sum.elim (fun y ↦ Sum.inl ⟨(a, y.1), y.2⟩) (fun _ ↦ Sum.inr 0)
  let hIdx : (Unit ⊕ (↥{y : N | (a, y) ∈ S} ⊕ Fin 1)) → S ⊕ Fin 1 :=
    Sum.elim (fun _ ↦ Sum.inr 0) hIdxR
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨Formula.relabel (Sum.map pickS id) (liftLeftFormula φE φ₁) ⊓
    Formula.relabel hIdx (liftRightFormula φE φ₂), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Formula.realize_inf,
    Formula.realize_relabel]
  have h1 : Formula.Realize (liftLeftFormula φE φ₁) (Sum.elim Subtype.val v ∘ Sum.map pickS id) ↔
      (v 0).1 = a := by
    dsimp only [Formula.Realize]; rw [realize_liftLeftFormula hφE,
      show Prod.fst ∘ (Sum.elim (Subtype.val : S → M × N) v ∘ Sum.map pickS id) =
        Sum.elim (Subtype.val : ↥(Prod.fst '' S) → M) (fun _ ↦ (v 0).1) from funext fun
        | .inl z => (Classical.choose_spec z.2).2 | .inr i => by simp [Subsingleton.elim i 0],
      Subsingleton.elim (Prod.fst ∘ default) default]
    simpa [Set.mem_ofPred_eq, Formula.Realize] using
      (Set.ext_iff.mp hφ₁ (fun _ : Fin 1 ↦ (v 0).1)).symm
  have h2 (hfst : (v 0).1 = a) :
      Formula.Realize (liftRightFormula φE φ₂) (Sum.elim Subtype.val v ∘ hIdx) ↔ (v 0).2 = b := by
    dsimp only [Formula.Realize]
    rw [show Sum.elim (Subtype.val : S → M × N) v ∘ hIdx =
          Sum.elim (fun _ : Unit ↦ v 0) (Sum.elim (Subtype.val : S → M × N) v ∘ hIdxR) from
          funext fun | .inl _ | .inr _ => rfl,
      realize_liftRightFormula hφE φ₂ (v 0) _
        (fun | .inl _ => hfst.symm | .inr _ => rfl) _ (fun j ↦ j.elim0),
      show Prod.snd ∘ (Sum.elim (Subtype.val : S → M × N) v ∘ hIdxR) =
          Sum.elim (Subtype.val : ↥{y : N | (a, y) ∈ S} → N) (fun _ ↦ (v 0).2) from funext fun
        | .inl _ => rfl | .inr i => by simp [hIdxR, Subsingleton.elim i 0],
      Subsingleton.elim (Prod.snd ∘ default) default]
    simpa [Set.mem_ofPred_eq, Formula.Realize] using
      (Set.ext_iff.mp hφ₂ (fun _ : Fin 1 ↦ (v 0).2)).symm
  exact ⟨fun hv0 ↦ ⟨h1.mpr (congrArg Prod.fst hv0), (h2 (congrArg Prod.fst hv0)).mpr
      (congrArg Prod.snd hv0)⟩, fun ⟨hl, hr⟩ ↦ let hf := h1.mp hl; Prod.ext hf ((h2 hf).mp hr)⟩

end TermAndLifting

section NormalForm
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}

private structure FVDecomp (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (α : Type*) (n r : ℕ) (cl : α ⊕ Fin n → Fin r) where
  m : ℕ
  ψ : Fin m → L₁.BoundedFormula α n
  σ : Fin m → L₂.Sentence
  θ : Fin m → ∀ c : Fin r, L₂.Formula {x : α ⊕ Fin n // cl x = c}

private def FVDecomp.Sound [L₁.IsRelational] [L₂.IsRelational] [L₁.Structure M] [L₂.Structure N]
    {α : Type*} {n r : ℕ} {cl : α ⊕ Fin n → Fin r}
    (d : FVDecomp L₁ L₂ α n r cl) (φ : (L₁.sum L₂).BoundedFormula α n) : Prop :=
  ∀ (a_vec : α ⊕ Fin n → M) (b_vec : α ⊕ Fin n → N),
    (∀ i j, a_vec i = a_vec j ↔ cl i = cl j) →
    (φ.Realize (fun a ↦ (a_vec (.inl a), b_vec (.inl a)))
        (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) ↔
      ∃ k : Fin d.m, (d.ψ k).Realize (a_vec ∘ Sum.inl) (a_vec ∘ Sum.inr) ∧
        (@Sentence.Realize L₂ N _ (d.σ k)) ∧
        ∀ c : Fin r, (d.θ k c).Realize (fun i : {x // cl x = c} ↦ b_vec i.1))
private noncomputable def FVDecomp.ofFintype {α : Type*} {n r : ℕ} {cl : α ⊕ Fin n → Fin r}
    {ι : Type*} [Fintype ι] (ψ : ι → L₁.BoundedFormula α n) (σ : ι → L₂.Sentence)
    (θ : ι → ∀ c : Fin r, L₂.Formula {x : α ⊕ Fin n // cl x = c}) : FVDecomp L₁ L₂ α n r cl :=
  ⟨Fintype.card ι, ψ ∘ (Fintype.equivFin ι).symm, σ ∘ (Fintype.equivFin ι).symm,
    θ ∘ (Fintype.equivFin ι).symm⟩
private lemma FVDecomp.ofFintype_sound [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} {n r : ℕ} {cl : α ⊕ Fin n → Fin r}
    {ι : Type*} [Fintype ι] (ψ : ι → L₁.BoundedFormula α n) (σ : ι → L₂.Sentence)
    (θ : ι → ∀ c : Fin r, L₂.Formula {x : α ⊕ Fin n // cl x = c})
    (φ : (L₁.sum L₂).BoundedFormula α n)
    (h : ∀ (a_vec : α ⊕ Fin n → M) (b_vec : α ⊕ Fin n → N),
      (∀ i j, a_vec i = a_vec j ↔ cl i = cl j) →
      (φ.Realize (fun a ↦ (a_vec (.inl a), b_vec (.inl a)))
          (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) ↔
        ∃ i : ι, (ψ i).Realize (a_vec ∘ Sum.inl) (a_vec ∘ Sum.inr) ∧
          (@Sentence.Realize L₂ N _ (σ i)) ∧
          ∀ c : Fin r, (θ i c).Realize (fun x : {x // cl x = c} ↦ b_vec x.1))) :
    FVDecomp.Sound (M := M) (N := N) (FVDecomp.ofFintype ψ σ θ) φ := fun a_vec b_vec hcl ↦ by
  rw [h a_vec b_vec hcl]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fintype.equivFin ι i, by simpa [FVDecomp.ofFintype] using hi⟩,
    fun ⟨k, hk⟩ ↦ ⟨_, hk⟩⟩

private lemma forall_exists_and_iff_exists_finset {ι : Type*} [Finite ι] {W : Type*}
    (P : ι → Prop) (Q : ι → W → Prop) :
    (∀ w : W, ∃ i : ι, P i ∧ Q i w) ↔
      ∃ J : Finset ι, (∀ i ∈ J, P i) ∧ ∀ w : W, ∃ i ∈ J, Q i w := by
  classical
  have := Fintype.ofFinite ι
  exact ⟨fun h ↦ ⟨Finset.univ.filter P, fun i hi ↦ (Finset.mem_filter.mp hi).2,
      fun w ↦ let ⟨i, hPi, hQi⟩ := h w; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPi⟩, hQi⟩⟩,
    fun ⟨J, hP, hQ⟩ w ↦ let ⟨i, hiJ, hQi⟩ := hQ w; ⟨i, hP i hiJ, hQi⟩⟩
private lemma forall_ab_exists_iff {A B ι : Type*} [Finite ι]
    (P : A → Prop) (Ψ : ι → A → Prop) (Φ : ι → B → Prop) (C : ι → Prop) :
    (∀ a : A, P a → ∀ b : B, ∃ k : ι, Ψ k a ∧ Φ k b ∧ C k) ↔
      ∃ 𝒥 : Finset (Finset ι), (∀ a : A, P a → ∃ J ∈ 𝒥, ∀ k ∈ J, Ψ k a) ∧
        (∀ J ∈ 𝒥, ∀ b : B, ∃ k ∈ J, Φ k b) ∧ (∀ J ∈ 𝒥, ∀ k ∈ J, C k) := by
  have := Fintype.ofFinite ι
  have step1 (p : {a : A // P a}) : (∀ b : B, ∃ k : ι, Ψ k p.1 ∧ Φ k b ∧ C k) ↔
      ∃ J : Finset ι, ((∀ k ∈ J, C k) ∧ (∀ b : B, ∃ k ∈ J, Φ k b)) ∧ (∀ k ∈ J, Ψ k p.1) :=
    ((forall_congr' fun b ↦ exists_congr fun k ↦ (by tauto :
        Ψ k p.1 ∧ Φ k b ∧ C k ↔ (Ψ k p.1 ∧ C k) ∧ Φ k b)).trans
      (forall_exists_and_iff_exists_finset (fun k ↦ Ψ k p.1 ∧ C k) Φ)).trans
      (exists_congr fun J ↦ by simp only [forall_and]; tauto)
  rw [show (∀ a : A, P a → ∀ b : B, ∃ k : ι, Ψ k a ∧ Φ k b ∧ C k) ↔
      ∀ p : {a : A // P a}, ∀ b : B, ∃ k : ι, Ψ k p.1 ∧ Φ k b ∧ C k from
      ⟨fun h p ↦ h p.1 p.2, fun h a ha ↦ h ⟨a, ha⟩⟩]
  simp_rw [step1]; rw [forall_exists_and_iff_exists_finset]
  refine exists_congr fun _ ↦ ?_; simp only [Subtype.forall, forall_and]; tauto
private lemma forall_not_and3_iff_exists_choice {ι : Type*} {r : ℕ}
    (P Q : ι → Prop) (R : ι → Fin r → Prop) :
    (∀ i : ι, ¬ (P i ∧ Q i ∧ ∀ c : Fin r, R i c)) ↔
      ∃ f : ι → Unit ⊕ (Unit ⊕ Fin r),
        (∀ i : ι, match f i with | .inl () => ¬ P i | _ => True) ∧
        (∀ i : ι, match f i with | .inr (.inl ()) => ¬ Q i | _ => True) ∧
        ∀ c : Fin r, ∀ i : ι, match f i with
          | .inr (.inr c₀) => c = c₀ → ¬ R i c₀ | _ => True := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨f, hf1, hf2, hf3⟩ i ⟨hP, hQ, hR⟩ ↦ ?_⟩
  · have hex (i : ι) : ∃ u : Unit ⊕ (Unit ⊕ Fin r),
        (match u with | .inl () => ¬ P i | _ => True) ∧
        (match u with | .inr (.inl ()) => ¬ Q i | _ => True) ∧
        ∀ c : Fin r, match u with | .inr (.inr c₀) => c = c₀ → ¬ R i c₀ | _ => True := by
      by_cases hP : P i; swap; · exact ⟨.inl (), hP, trivial, fun _ ↦ trivial⟩
      by_cases hQ : Q i; swap; · exact ⟨.inr (.inl ()), trivial, hQ, fun _ ↦ trivial⟩
      have ⟨c₀, hc₀⟩ : ∃ c : Fin r, ¬ R i c := by
        by_contra hall; push Not at hall; exact h i ⟨hP, hQ, hall⟩
      exact ⟨.inr (.inr c₀), trivial, trivial, fun c hc ↦ hc ▸ hc₀⟩
    choose f hf1 hf2 hf3 using hex; exact ⟨f, hf1, hf2, fun c i ↦ hf3 i c⟩
  · rcases hfi : f i with ⟨⟩ | (⟨⟩ | c₀) <;>
      [exact (hfi ▸ hf1 i) hP; exact (hfi ▸ hf2 i) hQ; exact (hfi ▸ hf3 c₀ i) rfl (hR c₀)]

private def lift1 {L : Language.{u₂, v₂}} {α γ : Type*} (g : γ → α ⊕ Fin 1) (φ : L.Formula γ) :
    L.BoundedFormula α 1 := BoundedFormula.relabel (n := 1) (k := 0) g φ
private lemma realize_lift1 {L : Language.{u₂, v₂}} [L.Structure N] {α γ : Type*}
    (g : γ → α ⊕ Fin 1) (φ : L.Formula γ) (v : α → N) (b : N) :
    (lift1 g φ).Realize v (Fin.snoc default b) ↔
      φ.Realize (Sum.elim v (fun _ : Fin 1 ↦ b) ∘ g) := by
  simp only [lift1, BoundedFormula.realize_relabel]
  rw [show Fin.snoc (default : Fin 0 → N) b ∘ Fin.castAdd 0 = fun _ : Fin 1 ↦ b from
      funext fun i ↦ by fin_cases i; exact Fin.snoc_last _ _,
    Subsingleton.elim (Fin.snoc (default : Fin 0 → N) b ∘ Fin.natAdd 1) (default : Fin 0 → N)]
  rfl
private lemma realize_lift1_sentence {L : Language.{u₂, v₂}} [L.Structure N] {α : Type*}
    (σ : L.Sentence) (v : α → N) (b : N) :
    (lift1 (Empty.elim : Empty → α ⊕ Fin 1) σ).Realize v (Fin.snoc default b) ↔
      @Sentence.Realize L N _ σ := by
  rw [realize_lift1, Sentence.Realize,
    Subsingleton.elim (Sum.elim v (fun _ : Fin 1 ↦ b) ∘ Empty.elim) default]
private lemma fv_hlift {L : Language.{u₂, v₂}} [L.Structure N] {ι α γ : Type*}
    (𝒥 : Finset (Finset ι)) (σ : ι → L.Sentence) (g : γ → α ⊕ Fin 1) (θ : ι → L.Formula γ)
    (v : α → N) :
    (∀ J ∈ 𝒥, ∀ b : N, ∃ k ∈ J, @Sentence.Realize L N _ (σ k) ∧
        (θ k).Realize (Sum.elim v (fun _ : Fin 1 ↦ b) ∘ g)) ↔
      ∀ J ∈ 𝒥, Formula.Realize (BoundedFormula.iSup fun k : J ↦
        lift1 Empty.elim (σ k.1) ⊓ lift1 g (θ k.1)).all v := by
  have h1 : _ ↔ ∀ J ∈ 𝒥, ∀ b : N, ∃ k ∈ J,
        (lift1 (Empty.elim : Empty → α ⊕ Fin 1) (σ k)).Realize v (Fin.snoc default b) ∧
        (lift1 g (θ k)).Realize v (Fin.snoc default b) :=
    forall_congr' fun J ↦ imp_congr_right fun _ ↦ forall_congr' fun b ↦ exists_congr fun k ↦
      and_congr_right fun _ ↦ and_congr
        (realize_lift1_sentence (σ k) v b).symm (realize_lift1 g (θ k) v b).symm
  refine h1.trans ?_
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iSup,
    BoundedFormula.realize_inf, Subtype.exists, exists_prop]

private def snocVec {α γ : Type*} {n : ℕ} (w : α ⊕ Fin n → γ) (z : γ) : α ⊕ Fin (n + 1) → γ :=
  Sum.elim (w ∘ Sum.inl) (Fin.snoc (w ∘ Sum.inr) z)
private lemma snocVec_castSucc {α γ : Type*} {n : ℕ} (w : α ⊕ Fin n → γ) (z : γ) (x : α ⊕ Fin n) :
    snocVec w z (Sum.map id Fin.castSucc x) = w x := by rcases x with _ | _ <;> simp [snocVec]
private lemma snocVec_last {α γ : Type*} {n : ℕ} (w : α ⊕ Fin n → γ) (z : γ) :
    snocVec w z (.inr (Fin.last n)) = z := by simp [snocVec]
private lemma snocVec_eq_iff {α γ : Type*} {n : ℕ} (w : α ⊕ Fin n → γ) (z : γ)
    (i j : α ⊕ Fin (n + 1)) : snocVec w z i = snocVec w z j ↔
      match i, j with
      | .inl a, .inl b => w (.inl a) = w (.inl b)
      | .inl a, .inr jj =>
        Fin.lastCases (w (.inl a) = z) (fun jj' ↦ w (.inl a) = w (.inr jj')) jj
      | .inr ii, .inl b =>
        Fin.lastCases (z = w (.inl b)) (fun ii' ↦ w (.inr ii') = w (.inl b)) ii
      | .inr ii, .inr jj =>
        Fin.lastCases (Fin.lastCases True (fun jj' ↦ z = w (.inr jj')) jj)
          (fun ii' ↦ Fin.lastCases (w (.inr ii') = z) (fun jj' ↦ w (.inr ii') = w (.inr jj')) jj)
          ii := by
  rcases i with a | ii <;> rcases j with b | jj
  · rfl
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;> simp [snocVec]
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;> simp [snocVec]
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;>
      simp [snocVec]
private def clExt {α : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) (c₀ : Fin r) :
    α ⊕ Fin (n + 1) → Fin r := snocVec cl c₀
private def clFresh {α : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) :
    α ⊕ Fin (n + 1) → Fin (r + 1) := snocVec (Fin.castSucc ∘ cl) (Fin.last r)
private def clExtNeMap {α : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) {c₀ c : Fin r}
    (hc : c ≠ c₀) : {y : α ⊕ Fin (n + 1) // clExt cl c₀ y = c} → {x : α ⊕ Fin n // cl x = c}
  | ⟨.inl a, hy⟩ => ⟨.inl a, hy⟩
  | ⟨.inr j, hy⟩ =>
    have hne : j ≠ Fin.last n := fun hlast ↦ hc <| by
      have h2 : clExt cl c₀ (.inr (Fin.last n)) = c := hlast ▸ hy
      rwa [clExt, snocVec_last, eq_comm] at h2
    ⟨.inr (j.castPred hne), by
      have h2 : clExt cl c₀ (Sum.map id Fin.castSucc (.inr (j.castPred hne))) = c := by
        simpa [Fin.castSucc_castPred] using hy
      rwa [clExt, snocVec_castSucc] at h2⟩
private lemma snocVec_eq_clExtNeMap {α γ : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r)
    {c₀ c : Fin r} (hc : c ≠ c₀) (w : α ⊕ Fin n → γ) (z : γ)
    (y : {y : α ⊕ Fin (n + 1) // clExt cl c₀ y = c}) :
    snocVec w z y.1 = w (clExtNeMap cl hc y).1 := by
  rcases y with ⟨a | j, hy⟩; · rfl
  dsimp only [clExtNeMap]
  conv_lhs => rw [← Fin.castSucc_castPred j fun hlast ↦ hc <| by
    have h2 : clExt cl c₀ (.inr (Fin.last n)) = c := hlast ▸ hy
    rwa [clExt, snocVec_last, eq_comm] at h2]
  exact snocVec_castSucc w z (.inr _)
private def clExtEqMap {α : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) (c : Fin r) :
    {y : α ⊕ Fin (n + 1) // clExt cl c y = c} → {x : α ⊕ Fin n // cl x = c} ⊕ Fin 1
  | ⟨.inl a, hy⟩ => .inl ⟨.inl a, hy⟩
  | ⟨.inr j, hy⟩ => if hlast : j = Fin.last n then .inr 0 else .inl ⟨.inr (j.castPred hlast), by
      have h2 : clExt cl c (Sum.map id Fin.castSucc (.inr (j.castPred hlast))) = c := by
        simpa [Fin.castSucc_castPred] using hy
      rwa [clExt, snocVec_castSucc] at h2⟩
private lemma snocVec_eq_clExtEqMap {α γ : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) (c : Fin r)
    (w : α ⊕ Fin n → γ) (z : γ) (y : {y : α ⊕ Fin (n + 1) // clExt cl c y = c}) :
    snocVec w z y.1 =
      Sum.elim (fun x : {x // cl x = c} ↦ w x.1) (fun _ : Fin 1 ↦ z) (clExtEqMap cl c y) := by
  rcases y with ⟨a | j, hy⟩; · rfl
  dsimp only [clExtEqMap]; split_ifs with hlast
  · subst hlast; exact snocVec_last w z
  · conv_lhs => rw [← Fin.castSucc_castPred j hlast]
    exact snocVec_castSucc w z (.inr _)
private def clFreshCastMap {α : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r) (c : Fin r) :
    {y : α ⊕ Fin (n + 1) // clFresh cl y = c.castSucc} → {x : α ⊕ Fin n // cl x = c}
  | ⟨.inl a, hy⟩ => ⟨.inl a, Fin.castSucc_inj.mp hy⟩
  | ⟨.inr j, hy⟩ =>
    have hne : j ≠ Fin.last n := fun hlast ↦ by
      have h2 : clFresh cl (.inr (Fin.last n)) = c.castSucc := hlast ▸ hy
      rw [clFresh, snocVec_last] at h2; exact Fin.castSucc_ne_last c h2.symm
    ⟨.inr (j.castPred hne), Fin.castSucc_inj.mp (by
      have h2 : clFresh cl (Sum.map id Fin.castSucc (.inr (j.castPred hne))) = c.castSucc := by
        simpa [Fin.castSucc_castPred] using hy
      rwa [clFresh, snocVec_castSucc] at h2)⟩
private lemma snocVec_eq_clFreshCastMap {α γ : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r)
    (c : Fin r) (w : α ⊕ Fin n → γ) (z : γ)
    (y : {y : α ⊕ Fin (n + 1) // clFresh cl y = c.castSucc}) :
    snocVec w z y.1 = w (clFreshCastMap cl c y).1 := by
  rcases y with ⟨a | j, hy⟩; · rfl
  dsimp only [clFreshCastMap]
  conv_lhs => rw [← Fin.castSucc_castPred j fun hlast ↦ by
    have h2 : clFresh cl (.inr (Fin.last n)) = c.castSucc := hlast ▸ hy
    rw [clFresh, snocVec_last] at h2; exact Fin.castSucc_ne_last c h2.symm]
  exact snocVec_castSucc w z (.inr _)
private lemma snocVec_eq_clFreshLast {α γ : Type*} {n r : ℕ} (cl : α ⊕ Fin n → Fin r)
    (w : α ⊕ Fin n → γ) (z : γ) (y : {y : α ⊕ Fin (n + 1) // clFresh cl y = Fin.last r}) :
    snocVec w z y.1 = z := by
  rcases y with ⟨a | j, hy⟩; · exact absurd hy (Fin.castSucc_ne_last _)
  by_cases hlast : j = Fin.last n; · subst hlast; exact snocVec_last w z
  have h2 : clFresh cl (Sum.map id Fin.castSucc (.inr (j.castPred hlast))) = Fin.last r := by
    simpa [Fin.castSucc_castPred] using hy
  rw [clFresh, snocVec_castSucc] at h2; exact absurd h2 (Fin.castSucc_ne_last _)

private noncomputable def diffAllFormula {L : Language.{u₁, v₁}} (α : Type*) [Fintype α] (n : ℕ) :
    L.BoundedFormula α (n + 1) :=
  BoundedFormula.iInf fun x : α ⊕ Fin n ↦
    ((Term.var (Sum.inr (Fin.last n))).bdEqual (Term.var (Sum.map id Fin.castSucc x))).not
private lemma realize_diffAllFormula {L : Language.{u₁, v₁}} [L.Structure M]
    {α : Type*} [Fintype α] {n : ℕ} (a_vec : α ⊕ Fin n → M) (a : M) :
    (diffAllFormula (L := L) α n).Realize (a_vec ∘ Sum.inl) (Fin.snoc (a_vec ∘ Sum.inr) a) ↔
      ∀ x : α ⊕ Fin n, a ≠ a_vec x := by
  simp only [diffAllFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_var]
  refine forall_congr' fun x ↦ not_congr ?_; rcases x with _ | _ <;> simp
private noncomputable def eqClassFormula {L : Language.{u₁, v₁}} {α : Type*} [Fintype α] {n r : ℕ}
    (cl : α ⊕ Fin n → Fin r) (c₀ : Fin r) : L.BoundedFormula α (n + 1) :=
  BoundedFormula.iSup fun x : {x : α ⊕ Fin n // cl x = c₀} ↦
    (Term.var (Sum.inr (Fin.last n))).bdEqual (Term.var (Sum.map id Fin.castSucc x.1))
private lemma realize_eqClassFormula {L : Language.{u₁, v₁}} [L.Structure M]
    {α : Type*} [Fintype α] {n r : ℕ} (cl : α ⊕ Fin n → Fin r) (c₀ : Fin r)
    (a_vec : α ⊕ Fin n → M) (a : M) :
    (eqClassFormula (L := L) cl c₀).Realize (a_vec ∘ Sum.inl) (Fin.snoc (a_vec ∘ Sum.inr) a) ↔
      ∃ x : {x : α ⊕ Fin n // cl x = c₀}, a = a_vec x.1 := by
  simp only [eqClassFormula, BoundedFormula.realize_iSup, BoundedFormula.realize_bdEqual,
    Term.realize_var]
  refine exists_congr fun ⟨x, _⟩ ↦ ?_; rcases x with _ | _ <;> simp

private noncomputable def fvDecompRelInr [L₁.IsRelational] [L₂.IsRelational] {α : Type*}
    {n r l : ℕ} (R₂ : L₂.Relations l) (ts : Fin l → (L₁.sum L₂).Term (α ⊕ Fin n))
    (cl : α ⊕ Fin n → Fin r) : FVDecomp L₁ L₂ α n r cl :=
  match l, R₂, ts with
  | 0, R₂, _ => ⟨1, fun _ ↦ ⊤, fun _ ↦ R₂.formula Fin.elim0, fun _ _ ↦ ⊤⟩
  | _ + 1, R₂, ts =>
    if ∀ i j, cl (relTermVar (ts i)) = cl (relTermVar (ts j)) then
      ⟨1, fun _ ↦ ⊤, fun _ ↦ ⊤, fun _ c ↦ if hc : ∀ i, cl (relTermVar (ts i)) = c then
          R₂.formula (fun i ↦ Term.var ⟨relTermVar (ts i), hc i⟩) else ⊤⟩
    else ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩

private noncomputable def fvDecomp [L₁.IsRelational] [L₂.IsRelational] {α : Type*} [Fintype α] :
    ∀ {n r : ℕ}, (L₁.sum L₂).BoundedFormula α n → (cl : α ⊕ Fin n → Fin r) →
      FVDecomp L₁ L₂ α n r cl
  | _, _, .falsum, _ => ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  | _, _, .equal t₁ t₂, cl =>
    let x₁ := relTermVar t₁; let x₂ := relTermVar t₂
    if hcl : cl x₁ = cl x₂ then
      ⟨1, fun _ ↦ ⊤, fun _ ↦ ⊤, fun _ c ↦ if hc : c = cl x₁ then
          (Term.var (⟨x₁, hc.symm⟩ : {x // cl x = c})).equal
            (Term.var (⟨x₂, hcl.symm.trans hc.symm⟩ : {x // cl x = c})) else ⊤⟩
    else ⟨0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  | _, _, .rel (.inl R₁) ts, _ =>
    ⟨1, fun _ ↦ R₁.boundedFormula (fun i ↦ Term.var (relTermVar (ts i))), fun _ ↦ ⊤, fun _ _ ↦ ⊤⟩
  | _, _, .rel (.inr R₂) ts, cl => fvDecompRelInr R₂ ts cl
  | _, r, .imp φ₁ φ₂, cl =>
    let d₁ := fvDecomp φ₁ cl; let d₂ := fvDecomp φ₂ cl
    FVDecomp.ofFintype (ι := (Fin d₁.m → Unit ⊕ (Unit ⊕ Fin r)) ⊕ Fin d₂.m)
      (fun | .inl f => BoundedFormula.iInf fun k₁ : Fin d₁.m ↦
              match f k₁ with | .inl () => (d₁.ψ k₁).not | _ => ⊤
           | .inr k₂ => d₂.ψ k₂)
      (fun | .inl f => Formula.iInf fun k₁ : Fin d₁.m ↦
              match f k₁ with | .inr (.inl ()) => (d₁.σ k₁).not | _ => ⊤
           | .inr k₂ => d₂.σ k₂)
      (fun | .inl f => fun c ↦ Formula.iInf fun k₁ : Fin d₁.m ↦
              match f k₁ with
              | .inr (.inr c₀) => if hc : c₀ = c then hc ▸ (d₁.θ k₁ c₀).not else ⊤ | _ => ⊤
           | .inr k₂ => d₂.θ k₂)
  | _, r, .all (n := n) φ, cl =>
    let dFr := fvDecomp φ (clFresh cl); let dEx := fun c₀ ↦ fvDecomp φ (clExt cl c₀)
    FVDecomp.ofFintype
      (ι := Finset (Finset (Fin dFr.m)) × ∀ c₀ : Fin r, Finset (Finset (Fin (dEx c₀).m)))
      (fun ⟨𝒥_fr, 𝒥_ex⟩ ↦
        ((diffAllFormula α n).imp (BoundedFormula.iSup fun J : 𝒥_fr ↦
          BoundedFormula.iInf fun k : J.1 ↦ dFr.ψ k.1)).all ⊓
        BoundedFormula.iInf fun c₀ : Fin r ↦
          ((eqClassFormula cl c₀).imp (BoundedFormula.iSup fun J : 𝒥_ex c₀ ↦
            BoundedFormula.iInf fun k : J.1 ↦ (dEx c₀).ψ k.1)).all)
      (fun ⟨𝒥_fr, _⟩ ↦ Formula.iInf fun J : 𝒥_fr ↦ (BoundedFormula.iSup fun k : J.1 ↦
        lift1 Empty.elim (dFr.σ k.1) ⊓ lift1 (fun _ ↦ .inr 0) (dFr.θ k.1 (Fin.last r))).all)
      (fun ⟨𝒥_fr, 𝒥_ex⟩ c ↦
        (Formula.iInf fun J : 𝒥_fr ↦ Formula.iInf fun k : J.1 ↦
          Formula.relabel (clFreshCastMap cl c) (dFr.θ k.1 c.castSucc)) ⊓
        (Formula.iInf fun J : 𝒥_ex c ↦ (BoundedFormula.iSup fun k : J.1 ↦
          lift1 Empty.elim ((dEx c).σ k.1) ⊓ lift1 (clExtEqMap cl c) ((dEx c).θ k.1 c)).all) ⊓
        (Formula.iInf fun c₀ : {c₀ : Fin r // c ≠ c₀} ↦ Formula.iInf fun J : 𝒥_ex c₀.1 ↦
          Formula.iInf fun k : J.1 ↦ Formula.relabel (clExtNeMap cl c₀.2) ((dEx c₀.1).θ k.1 c)))

private lemma fvDecomp_imp_sound [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} [Fintype α] {n r : ℕ}
    {φ₁ φ₂ : (L₁.sum L₂).BoundedFormula α n} {cl : α ⊕ Fin n → Fin r}
    (ih₁ : (fvDecomp φ₁ cl).Sound (M := M) (N := N) φ₁)
    (ih₂ : (fvDecomp φ₂ cl).Sound (M := M) (N := N) φ₂) :
    (fvDecomp (φ₁.imp φ₂) cl).Sound (M := M) (N := N) (φ₁.imp φ₂) := by
  refine FVDecomp.ofFintype_sound _ _ _ _ fun a_vec b_vec hcl ↦ ?_
  rw [BoundedFormula.realize_imp, imp_iff_not_or, ih₁ a_vec b_vec hcl, ih₂ a_vec b_vec hcl,
    not_exists, forall_not_and3_iff_exists_choice]
  simp only [Sum.exists, BoundedFormula.realize_iInf, Sentence.Realize, Formula.realize_iInf]
  refine or_congr (exists_congr fun f ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun k₁ ↦ ?_, fun k₁ ↦ ?_,
    fun c k₁ ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨fun k₁ ↦ ?_, fun k₁ ↦ ?_, fun c k₁ ↦ ?_⟩⟩) Iff.rfl
  · rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | _) <;> [simpa [hfk] using h1 k₁; simp; simp]
  · rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | _) <;> [simp; simpa [hfk] using h2 k₁; simp]
  · rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | c₀); · simp
    · simp
    · by_cases hc : c₀ = c; · subst hc; simpa [hfk] using h3 c₀ k₁
      · simp [hc]
  · have hk := h1 k₁; rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | _) <;>
      [simpa [hfk] using hk; trivial; trivial]
  · have hk := h2 k₁; rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | _) <;>
      [trivial; simpa [hfk] using hk; trivial]
  · have hk := h3 c k₁; rcases hfk : f k₁ with ⟨⟩ | (⟨⟩ | c₀)
    · trivial
    · trivial
    · rintro rfl; simpa [hfk] using hk

private lemma fvDecomp_all_sound [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} [Fintype α] {n r : ℕ}
    {φ : (L₁.sum L₂).BoundedFormula α (n + 1)} {cl : α ⊕ Fin n → Fin r}
    (ihFr : (fvDecomp φ (clFresh cl)).Sound (M := M) (N := N) φ)
    (ihEx : ∀ c₀ : Fin r, (fvDecomp φ (clExt cl c₀)).Sound (M := M) (N := N) φ) :
    (fvDecomp φ.all cl).Sound (M := M) (N := N) φ.all := by
  refine FVDecomp.ofFintype_sound _ _ _ _ fun a_vec b_vec hcl ↦ ?_
  rw [BoundedFormula.realize_all]
  have hsnoc (a : M) (b : N) : Fin.snoc (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) (a, b) =
      fun j ↦ (snocVec a_vec a (.inr j), snocVec b_vec b (.inr j)) := by
    ext j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [snocVec]
  have hsplit : (∀ p : M × N, φ.Realize (fun a ↦ (a_vec (.inl a), b_vec (.inl a)))
        (Fin.snoc (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) p)) ↔
      ((∀ a : M, (∀ x : α ⊕ Fin n, a ≠ a_vec x) → ∀ b : N,
        φ.Realize (fun u ↦ (snocVec a_vec a (.inl u), snocVec b_vec b (.inl u)))
          (fun j ↦ (snocVec a_vec a (.inr j), snocVec b_vec b (.inr j)))) ∧
      ∀ c₀ : Fin r, ∀ a : M, (∃ x : {x : α ⊕ Fin n // cl x = c₀}, a = a_vec x.1) → ∀ b : N,
        φ.Realize (fun u ↦ (snocVec a_vec a (.inl u), snocVec b_vec b (.inl u)))
          (fun j ↦ (snocVec a_vec a (.inr j), snocVec b_vec b (.inr j)))) := by
    simp_rw [hsnoc]
    refine ⟨fun h ↦ ⟨fun a _ b ↦ h (a, b), fun _ a _ b ↦ h (a, b)⟩, fun ⟨hfr, hex⟩ ⟨a, b⟩ ↦ ?_⟩
    by_cases hmem : ∃ x : α ⊕ Fin n, a = a_vec x
    · obtain ⟨x, hx⟩ := hmem; exact hex (cl x) a ⟨⟨x, rfl⟩, hx⟩ b
    · push Not at hmem; exact hfr a hmem b
  rw [hsplit]
  let dFr := fvDecomp φ (clFresh cl); let dEx := fun c₀ ↦ fvDecomp φ (clExt cl c₀)
  have hclFr (a : M) (ha : ∀ x : α ⊕ Fin n, a ≠ a_vec x) (i j) :
      snocVec a_vec a i = snocVec a_vec a j ↔ clFresh cl i = clFresh cl j := by
    rw [snocVec_eq_iff, clFresh, snocVec_eq_iff]
    rcases i with ai | ii <;> rcases j with aj | jj
    · exact (hcl (.inl ai) (.inl aj)).trans Fin.castSucc_inj.symm
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;>
        simp [Fin.castSucc_ne_last, (ha (.inl ai)).symm, hcl]
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;>
        simp [(Fin.castSucc_ne_last _).symm, ha (.inl aj), hcl]
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;>
        simp [(Fin.castSucc_ne_last _).symm, Fin.castSucc_ne_last, ha, (ha _).symm, hcl]
  have hclEx (c₀ : Fin r) (a : M) (ha : ∃ x : {x // cl x = c₀}, a = a_vec x.1) (i j) :
      snocVec a_vec a i = snocVec a_vec a j ↔ clExt cl c₀ i = clExt cl c₀ j := by
    rcases ha with ⟨⟨x₀, rfl⟩, rfl⟩; rw [snocVec_eq_iff, clExt, snocVec_eq_iff]
    rcases i with ai | ii <;> rcases j with aj | jj
    · exact hcl (.inl ai) (.inl aj)
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;> simp [hcl]
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;> simp [hcl]
    · refine Fin.lastCases ?_ (fun _ ↦ ?_) ii <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) jj <;>
        simp [hcl]
  have hbodyFr (a : M) (ha : ∀ x, a ≠ a_vec x) (b : N) :
      φ.Realize (fun u ↦ (snocVec a_vec a (.inl u), snocVec b_vec b (.inl u)))
        (fun j ↦ (snocVec a_vec a (.inr j), snocVec b_vec b (.inr j))) ↔
      ∃ k : Fin dFr.m, (dFr.ψ k).Realize (a_vec ∘ Sum.inl) (Fin.snoc (a_vec ∘ Sum.inr) a) ∧
        (@Sentence.Realize L₂ N _ (dFr.σ k) ∧ (dFr.θ k (Fin.last r)).Realize (fun _ ↦ b)) ∧
        ∀ c : Fin r, (dFr.θ k c.castSucc).Realize (fun y ↦ b_vec (clFreshCastMap cl c y).1) := by
    rw [ihFr _ _ (hclFr a ha)]
    have hL : (fun y : {y // clFresh cl y = Fin.last r} ↦ snocVec b_vec b y.1) = fun _ ↦ b :=
      funext (snocVec_eq_clFreshLast cl b_vec b)
    have hC (c : Fin r) : (fun y : {y // clFresh cl y = c.castSucc} ↦ snocVec b_vec b y.1) =
        fun y ↦ b_vec (clFreshCastMap cl c y).1 := funext (snocVec_eq_clFreshCastMap cl c b_vec b)
    exact exists_congr fun k ↦ and_congr Iff.rfl
      ⟨fun ⟨hσ, hθ⟩ ↦ ⟨⟨hσ, hL ▸ hθ (Fin.last r)⟩, fun c ↦ hC c ▸ hθ c.castSucc⟩,
       fun ⟨⟨hσ, hθl⟩, hθc⟩ ↦ ⟨hσ, Fin.lastCases (hL.symm ▸ hθl) fun c ↦ (hC c).symm ▸ hθc c⟩⟩
  have hbodyEx (c₀ : Fin r) (a : M) (ha : ∃ x : {x // cl x = c₀}, a = a_vec x.1) (b : N) :
      φ.Realize (fun u ↦ (snocVec a_vec a (.inl u), snocVec b_vec b (.inl u)))
        (fun j ↦ (snocVec a_vec a (.inr j), snocVec b_vec b (.inr j))) ↔
      ∃ k : Fin (dEx c₀).m,
        ((dEx c₀).ψ k).Realize (a_vec ∘ Sum.inl) (Fin.snoc (a_vec ∘ Sum.inr) a) ∧
        (@Sentence.Realize L₂ N _ ((dEx c₀).σ k) ∧ ((dEx c₀).θ k c₀).Realize
          (Sum.elim (fun x : {x // cl x = c₀} ↦ b_vec x.1) (fun _ : Fin 1 ↦ b) ∘
            clExtEqMap cl c₀)) ∧
        ∀ c : Fin r, (hc : c ≠ c₀) →
          ((dEx c₀).θ k c).Realize (fun y ↦ b_vec (clExtNeMap cl hc y).1) := by
    rw [ihEx c₀ _ _ (hclEx c₀ a ha)]
    have hEq : (fun y : {y // clExt cl c₀ y = c₀} ↦ snocVec b_vec b y.1) =
        Sum.elim (fun x : {x // cl x = c₀} ↦ b_vec x.1) (fun _ : Fin 1 ↦ b) ∘ clExtEqMap cl c₀ :=
      funext (snocVec_eq_clExtEqMap cl c₀ b_vec b)
    have hNe (c : Fin r) (hc : c ≠ c₀) :
        (fun y : {y // clExt cl c₀ y = c} ↦ snocVec b_vec b y.1) =
          fun y ↦ b_vec (clExtNeMap cl hc y).1 := funext (snocVec_eq_clExtNeMap cl hc b_vec b)
    refine exists_congr fun k ↦ and_congr Iff.rfl
      ⟨fun ⟨hσ, hθ⟩ ↦ ⟨⟨hσ, hEq ▸ hθ c₀⟩, fun c hc ↦ hNe c hc ▸ hθ c⟩,
       fun ⟨⟨hσ, hθ0⟩, hθc⟩ ↦ ⟨hσ, fun c ↦ ?_⟩⟩
    by_cases hc : c = c₀; · subst hc; exact hEq.symm ▸ hθ0
    · exact (hNe c hc).symm ▸ hθc c hc
  rw [(forall_congr' fun a ↦ imp_congr_right fun ha ↦ forall_congr' fun b ↦
      hbodyFr a ha b).trans (forall_ab_exists_iff _ _ _ _),
    forall_congr' fun c₀ ↦ (forall_congr' fun a ↦ imp_congr_right fun ha ↦
      forall_congr' fun b ↦ hbodyEx c₀ a ha b).trans (forall_ab_exists_iff _ _ _ _),
    Classical.skolem]
  simp only [Prod.exists, Sentence.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_diffAllFormula,
    BoundedFormula.realize_iSup, BoundedFormula.realize_iInf, realize_eqClassFormula,
    Subtype.exists, Subtype.forall, Formula.realize_iInf, Formula.realize_inf,
    Formula.realize_relabel]
  rw [← exists_and_right]; simp_rw [← exists_and_left]
  refine exists_congr fun 𝒥_fr ↦ exists_congr fun 𝒥_ex ↦ ?_
  have hfr := fv_hlift 𝒥_fr dFr.σ (fun _ ↦ (.inr 0 : Empty ⊕ Fin 1))
    (fun k ↦ dFr.θ k (Fin.last r)) (default : Empty → N)
  have hex (c : Fin r) := fv_hlift (𝒥_ex c) (dEx c).σ (clExtEqMap cl c) (fun k ↦ (dEx c).θ k c)
    (fun x : {x // cl x = c} ↦ b_vec x.1)
  simp only [exists_prop]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨h1, fun c₀ ↦ (h4 c₀).1⟩, hfr.mp h2, fun c ↦
      ⟨⟨fun J hJ k hk ↦ h3 J hJ k hk c, (hex c).mp (h4 c).2.1⟩,
        fun c₀ hc J hJ k hk ↦ (h4 c₀).2.2 J hJ k hk c hc⟩⟩,
    fun ⟨⟨h1, h1'⟩, h2, h3⟩ ↦ ⟨⟨h1, hfr.mpr h2, fun J hJ k hk c ↦ (h3 c).1.1 J hJ k hk⟩,
      fun c₀ ↦ ⟨h1' c₀, (hex c₀).mpr (h3 c₀).1.2,
        fun J hJ k hk c hc ↦ (h3 c).2 c₀ hc J hJ k hk⟩⟩⟩

private lemma realize_relTerm_sum [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} {n : ℕ} (t : (L₁.sum L₂).Term (α ⊕ Fin n))
    (a_vec : α ⊕ Fin n → M) (b_vec : α ⊕ Fin n → N) :
    t.realize (Sum.elim (fun a ↦ (a_vec (.inl a), b_vec (.inl a)))
        (fun j ↦ (a_vec (.inr j), b_vec (.inr j)))) =
      (a_vec (relTermVar t), b_vec (relTermVar t)) := by
  conv_lhs => rw [relTerm_eq_var t]
  rw [Term.realize_var]; cases relTermVar t <;> rfl

private lemma fvDecomp_sound [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} [Fintype α] :
    ∀ {n r : ℕ} (φ : (L₁.sum L₂).BoundedFormula α n) (cl : α ⊕ Fin n → Fin r),
      (fvDecomp φ cl).Sound (M := M) (N := N) φ
  | _, _, .falsum, _ => fun _ _ _ ↦ by simp [fvDecomp, BoundedFormula.Realize]
  | _, _, .equal t₁ t₂, cl => by
    by_cases hcl_eq : cl (relTermVar t₁) = cl (relTermVar t₂)
    · simp only [fvDecomp, hcl_eq, dite_true]; intro a_vec b_vec hcl
      simp only [BoundedFormula.Realize]
      rw [realize_relTerm_sum t₁, realize_relTerm_sum t₂]
      simp only [Prod.mk.injEq, Fin.exists_fin_one, Sentence.Realize, Formula.realize_top,
        true_and, (hcl _ _).mpr hcl_eq]
      refine ⟨fun hb ↦ ⟨fun h ↦ h.elim, fun c ↦ ?_⟩, fun ⟨_, hall⟩ ↦ by
        simpa [Formula.realize_equal] using hall (cl (relTermVar t₂))⟩
      by_cases hc : c = cl (relTermVar t₂) <;> simp [hc, Formula.realize_equal, hb]
    · simp only [fvDecomp, hcl_eq, dite_false]; intro a_vec b_vec hcl
      simp only [BoundedFormula.Realize]
      rw [realize_relTerm_sum t₁, realize_relTerm_sum t₂]
      simp only [Prod.mk.injEq, IsEmpty.exists_iff, iff_false, not_and]
      exact fun ha _ ↦ hcl_eq ((hcl _ _).mp ha)
  | _, _, .rel (.inl R₁) ts, _ => fun a_vec b_vec _ ↦ by
    simp only [fvDecomp, BoundedFormula.Realize, BoundedFormula.realize_rel, Fin.exists_fin_one,
      Sentence.Realize, Formula.realize_top, compStructure_relMap_inl, forall_true_iff, and_self,
      and_true]
    refine iff_of_eq (congrArg (Structure.RelMap R₁) (funext fun i ↦ ?_))
    rw [relTerm_eq_var (ts i), Term.realize_var, Term.realize_var]
    cases relTermVar (ts i) <;> rfl
  | _, _, .rel (l := l) (.inr R₂) ts, cl => by
    change (fvDecompRelInr R₂ ts cl).Sound _; cases l with
    | zero =>
      intro a_vec b_vec _
      simp only [fvDecompRelInr, BoundedFormula.Realize, compStructure_relMap_inr,
        Fin.exists_fin_one, Sentence.Realize, Formula.realize_top, Formula.realize_rel,
        forall_true_iff, and_true]
      rw [show (fun i : Fin 0 ↦ ((ts i).realize (Sum.elim
            (fun a ↦ (a_vec (.inl a), b_vec (.inl a)))
            (fun j ↦ (a_vec (.inr j), b_vec (.inr j))))).2) =
          fun i : Fin 0 ↦ (Fin.elim0 i : L₂.Term Empty).realize default from
          funext fun i ↦ i.elim0]
      exact ⟨fun h ↦ ⟨fun f ↦ f.elim, h.2⟩, fun h ↦ ⟨fun i ↦ i.elim0, h.2⟩⟩
    | succ k =>
      dsimp only [fvDecompRelInr]; split_ifs with hall_cl <;> intro a_vec b_vec hcl
      · simp only [BoundedFormula.Realize, compStructure_relMap_inr, Fin.exists_fin_one,
          Sentence.Realize, Formula.realize_top, true_and]
        simp_rw [realize_relTerm_sum _ a_vec b_vec]
        rw [and_iff_right (fun i j ↦ (hcl _ _).mpr (hall_cl i j))]
        refine ⟨fun hR ↦ ⟨fun h ↦ h.elim, fun c ↦ ?_⟩, fun ⟨_, hall_c⟩ ↦ ?_⟩
        · by_cases hc : ∀ i, cl (relTermVar (ts i)) = c <;> simp [hc, Formula.realize_rel, hR]
        · have h0 := hall_c (cl (relTermVar (ts 0))); split_ifs at h0 with hc0
          · simpa [Formula.realize_rel] using h0
          · exact absurd (fun i ↦ hall_cl i 0) hc0
      · simp only [BoundedFormula.Realize, compStructure_relMap_inr, IsEmpty.exists_iff,
          iff_false, not_and]
        simp_rw [realize_relTerm_sum _ a_vec b_vec]
        exact fun hall_a _ ↦ hall_cl (fun i j ↦ (hcl _ _).mp (hall_a i j))
  | _, _, .imp φ₁ φ₂, cl => fvDecomp_imp_sound (fvDecomp_sound φ₁ cl) (fvDecomp_sound φ₂ cl)
  | _, _, .all φ, cl =>
    fvDecomp_all_sound (fvDecomp_sound φ (clFresh cl)) (fun c₀ ↦ fvDecomp_sound φ (clExt cl c₀))
end NormalForm

section Consequences
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {M : Type w₁} {N : Type w₂}

private lemma formula_realize_comp_vec [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] {α : Type*} (φ : (L₁.sum L₂).Formula α)
    (a_vec : α ⊕ Fin 0 → M) (b_vec : α ⊕ Fin 0 → N) :
    φ.Realize (fun x : α ↦ (a_vec (.inl x), b_vec (.inl x))) ↔
      BoundedFormula.Realize φ (fun x ↦ (a_vec (.inl x), b_vec (.inl x)))
        (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) := by
  dsimp only [Formula.Realize]
  rw [Subsingleton.elim (default : Fin 0 → M × N) (fun j ↦ (a_vec (.inr j), b_vec (.inr j)))]

private lemma mem_dcl_of_formula_realize {L : Language.{u₁, v₁}} {X : Type w₁} [L.Structure X]
    {S : Set X} {a : X} {α : Type*} (g : α → ↥S ⊕ Fin 1) (ψ : L.Formula α)
    (hψ : ∀ u : Fin 1 → X, ψ.Realize (Sum.elim Subtype.val u ∘ g) ↔ u 0 = a) : a ∈ L.dcl X S := by
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
  exact ⟨Formula.relabel g ψ, Set.ext fun u ↦ by
    simpa [Set.mem_ofPred_eq, Formula.realize_relabel] using (hψ u).symm⟩

private lemma exists_fvDecomp_of_mem_dcl_comp [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N]
    {S : Set (M × N)} {a : M} {b : N} (hab : (a, b) ∈ (L₁.sum L₂).dcl (M × N) S) :
    ∃ (T : Finset (M × N)) (_ : (T : Set (M × N)) ⊆ S)
      (φ : (L₁.sum L₂).Formula (↥(T : Set (M × N)) ⊕ Fin 1))
      (r : ℕ) (cl : (↥(T : Set (M × N)) ⊕ Fin 1) ⊕ Fin 0 → Fin r),
      (∀ u : Fin 1 → M × N, φ.Realize (Sum.elim Subtype.val u) ↔ u = fun _ ↦ (a, b)) ∧
      (∀ i j, Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1) (fun _ : Fin 1 ↦ a))
          Fin.elim0 i = Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1)
          (fun _ : Fin 1 ↦ a)) Fin.elim0 j ↔ cl i = cl j) ∧
      ∃ k : Fin (fvDecomp φ cl).m,
        ((fvDecomp φ cl).ψ k).Realize (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1)
          (fun _ : Fin 1 ↦ a)) Fin.elim0 ∧
        (@Sentence.Realize L₂ N _ ((fvDecomp φ cl).σ k)) ∧
        ∀ c : Fin r, ((fvDecomp φ cl).θ k c).Realize (fun x : {x // cl x = c} ↦
          Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ b))
            Fin.elim0 x.1) := by
  classical
  rw [mem_dcl_iff, Set.Definable₁, Set.definable_iff_finitely_definable] at hab
  obtain ⟨T, hTS, hTdef⟩ := hab; obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hTdef
  have hφ_iff (u : Fin 1 → M × N) : φ.Realize (Sum.elim Subtype.val u) ↔ u = fun _ ↦ (a, b) := by
    have hm := Set.ext_iff.mp hφ u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm
    exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact hm.mpr h, fun h ↦ hm.mp (congrFun h 0)⟩
  let α := ↥(T : Set (M × N)) ⊕ Fin 1
  let a_vec : α ⊕ Fin 0 → M :=
    Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1) (fun _ : Fin 1 ↦ a)) Fin.elim0
  let b_vec : α ⊕ Fin 0 → N :=
    Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ b)) Fin.elim0
  have := Fintype.ofFinite (Set.range a_vec); let e := Fintype.equivFin (Set.range a_vec)
  let cl : α ⊕ Fin 0 → Fin (Fintype.card (Set.range a_vec)) := fun x ↦ e ⟨a_vec x, ⟨x, rfl⟩⟩
  have hcl (i j) : a_vec i = a_vec j ↔ cl i = cl j :=
    ⟨fun h ↦ by simp [cl, h], fun h ↦ congrArg Subtype.val (e.injective h)⟩
  have hφ0 : BoundedFormula.Realize φ (fun x ↦ (a_vec (.inl x), b_vec (.inl x)))
      (fun j ↦ (a_vec (.inr j), b_vec (.inr j))) := by
    rw [← formula_realize_comp_vec, show (fun x : α ↦ (a_vec (.inl x), b_vec (.inl x))) =
        Sum.elim Subtype.val (fun _ : Fin 1 ↦ (a, b)) from funext fun | .inl _ | .inr _ => rfl]
    exact (hφ_iff (fun _ ↦ (a, b))).mpr rfl
  obtain ⟨k, hψ, hσ, hθ⟩ := (fvDecomp_sound φ cl a_vec b_vec hcl).mp hφ0
  exact ⟨T, hTS, φ, _, cl, hφ_iff, hcl, k, hψ, hσ, hθ⟩

/-- **Definable closure projection (first coordinate)**: `(a, b) ∈ dcl(S) → a ∈ dcl(fst '' S)`. -/
theorem fst_mem_dcl_of_mem_dcl_comp [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] (S : Set (M × N)) {a : M} {b : N}
    (hab : (a, b) ∈ (L₁.sum L₂).dcl (M × N) S) : a ∈ L₁.dcl M (Prod.fst '' S) := by
  obtain ⟨T, hTS, φ, r, cl, hφ_iff, hcl, k, hψ, hσ, hθ⟩ := exists_fvDecomp_of_mem_dcl_comp hab
  let α := ↥(T : Set (M × N)) ⊕ Fin 1
  let b_vec : α ⊕ Fin 0 → N :=
    Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ b)) Fin.elim0
  let eqPat : L₁.BoundedFormula α 0 := BoundedFormula.iInf fun i ↦ BoundedFormula.iInf fun j ↦
    if cl (.inl i) = cl (.inl j) then (Term.var (.inl i)).bdEqual (Term.var (.inl j))
    else ((Term.var (.inl i)).bdEqual (Term.var (.inl j))).not
  let mapFst : α → ↥(Prod.fst '' S) ⊕ Fin 1 :=
    Sum.map (fun t : ↥(T : Set (M × N)) ↦ ⟨t.1.1, ⟨t.1, hTS t.2, rfl⟩⟩) id
  refine mem_dcl_of_formula_realize mapFst (eqPat ⊓ (fvDecomp φ cl).ψ k) fun u ↦ ?_
  dsimp only [Formula.Realize]; rw [BoundedFormula.realize_inf]
  refine ⟨fun ⟨heqP, hψ'⟩ ↦ ?_, fun hu ↦ ?_⟩
  · let a'_vec : α ⊕ Fin 0 → M :=
      Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1) (fun _ : Fin 1 ↦ u 0)) Fin.elim0
    rw [show Sum.elim (Subtype.val : ↥(Prod.fst '' S) → M) u ∘ mapFst = a'_vec ∘ Sum.inl from
      funext fun | .inl _ => rfl | .inr i => by fin_cases i; rfl] at heqP hψ'
    have hcl' (i j) : a'_vec i = a'_vec j ↔ cl i = cl j := by
      rcases i with i | j; swap; · exact j.elim0
      rcases j with i' | j'; swap; · exact j'.elim0
      have hij := (BoundedFormula.realize_iInf.mp ((BoundedFormula.realize_iInf.mp heqP) i)) i'
      split_ifs at hij with hc <;> simp only [BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_var] at hij
      · exact ⟨fun _ ↦ hc, fun _ ↦ hij⟩
      · exact ⟨fun h ↦ absurd h hij, fun h ↦ absurd h hc⟩
    have hφ' : φ.Realize (Sum.elim Subtype.val (fun _ : Fin 1 ↦ (u 0, b))) := by
      rw [show Sum.elim Subtype.val (fun _ : Fin 1 ↦ (u 0, b)) =
          fun x : α ↦ (a'_vec (.inl x), b_vec (.inl x)) from funext fun | .inl _ | .inr _ => rfl,
        formula_realize_comp_vec, fvDecomp_sound φ cl a'_vec b_vec hcl']
      exact ⟨k, hψ', hσ, hθ⟩
    exact congrArg Prod.fst (congrFun ((hφ_iff (fun _ ↦ (u 0, b))).mp hφ') 0)
  · rw [show Sum.elim (Subtype.val : ↥(Prod.fst '' S) → M) u ∘ mapFst =
        Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1) (fun _ : Fin 1 ↦ a) from funext fun
      | .inl _ => rfl | .inr i => by fin_cases i; exact hu]
    refine ⟨?_, hψ⟩; simp only [eqPat, BoundedFormula.realize_iInf]; intro i j; split_ifs with hc
    · simpa [BoundedFormula.realize_bdEqual] using (hcl (.inl i) (.inl j)).mpr hc
    · simpa [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual] using
        fun h ↦ hc ((hcl (.inl i) (.inl j)).mp h)

/-- **Definable closure projection (second coordinate)**: `(a, b) ∈ dcl(S) → b ∈ dcl(S_a)`. -/
theorem snd_mem_dcl_of_mem_dcl_comp [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] (S : Set (M × N)) {a : M} {b : N}
    (hab : (a, b) ∈ (L₁.sum L₂).dcl (M × N) S) : b ∈ L₂.dcl N {y : N | (a, y) ∈ S} := by
  obtain ⟨T, hTS, φ, r, cl, hφ_iff, hcl, k, hψ, hσ, hθ⟩ := exists_fvDecomp_of_mem_dcl_comp hab
  let α := ↥(T : Set (M × N)) ⊕ Fin 1; let c₀ := cl (.inl (.inr 0))
  let a_vec : α ⊕ Fin 0 → M :=
    Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.1) (fun _ : Fin 1 ↦ a)) Fin.elim0
  let g : {x : α ⊕ Fin 0 // cl x = c₀} → ↥{y : N | (a, y) ∈ S} ⊕ Fin 1
    | ⟨.inl (.inl t), ht⟩ => .inl ⟨t.1.2, by
        have htT : t.1 ∈ (T : Set (M × N)) := t.2
        have heq : t.1 = (a, t.1.2) := Prod.ext ((hcl (.inl (.inl t)) (.inl (.inr 0))).mpr ht) rfl
        exact hTS (heq ▸ htT)⟩
    | ⟨.inl (.inr j), _⟩ => .inr j | ⟨.inr j, _⟩ => j.elim0
  refine mem_dcl_of_formula_realize g ((fvDecomp φ cl).θ k c₀) fun u ↦ ?_
  let b'_vec : α ⊕ Fin 0 → N :=
    Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ u 0)) Fin.elim0
  rw [show Sum.elim (Subtype.val : ↥{y : N | (a, y) ∈ S} → N) u ∘ g =
      fun x : {x // cl x = c₀} ↦ b'_vec x.1 from funext fun
    | ⟨.inl (.inl _), _⟩ => rfl | ⟨.inl (.inr j), _⟩ => by fin_cases j; rfl
    | ⟨.inr j, _⟩ => j.elim0]
  have hθ_other (c : Fin _) (hc : c ≠ c₀) :
      ((fvDecomp φ cl).θ k c).Realize (fun x : {x // cl x = c} ↦ b'_vec x.1) := by
    rw [show (fun x : {x // cl x = c} ↦ b'_vec x.1) = fun x : {x // cl x = c} ↦
        Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ b))
          Fin.elim0 x.1 from funext fun
      | ⟨.inl (.inl _), _⟩ => rfl | ⟨.inl (.inr j), hx⟩ => by fin_cases j; exact absurd hx.symm hc
      | ⟨.inr j, _⟩ => j.elim0]; exact hθ c
  refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_⟩
  · have hφ' : φ.Realize (Sum.elim Subtype.val (fun _ : Fin 1 ↦ (a, u 0))) := by
      rw [show Sum.elim Subtype.val (fun _ : Fin 1 ↦ (a, u 0)) =
          fun x : α ↦ (a_vec (.inl x), b'_vec (.inl x)) from funext fun | .inl _ | .inr _ => rfl,
        formula_realize_comp_vec, fvDecomp_sound φ cl a_vec b'_vec hcl]
      exact ⟨k, hψ, hσ, fun c ↦ if hc : c = c₀ then hc ▸ h0 else hθ_other c hc⟩
    exact congrArg Prod.snd (congrFun ((hφ_iff (fun _ ↦ (a, u 0))).mp hφ') 0)
  · rw [show (fun x : {x // cl x = c₀} ↦ b'_vec x.1) = fun x : {x // cl x = c₀} ↦
        Sum.elim (Sum.elim (fun t : ↥(T : Set (M × N)) ↦ t.1.2) (fun _ : Fin 1 ↦ b))
          Fin.elim0 x.1 from funext fun
      | ⟨.inl (.inl _), _⟩ => rfl | ⟨.inl (.inr j), _⟩ => by fin_cases j; exact hu
      | ⟨.inr j, _⟩ => j.elim0]; exact hθ c₀

/-- **Semantic rigidity equivalence for compositions** (`M[N]` over `S`). -/
theorem isSemanticallyRigidOver_comp_iff [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (S : Set (M × N)) :
    IsSemanticallyRigidOver (L₁.sum L₂) (M × N) S ↔
      IsSemanticallyRigidOver L₁ M (Prod.fst '' S) ∧
        ∀ a : M, IsSemanticallyRigidOver L₂ N {y : N | (a, y) ∈ S} := by
  classical
  simp only [isSemanticallyRigidOver_iff]
  refine ⟨fun hrig ↦ ⟨fun g hg x ↦ ?_, fun a h hh y ↦ ?_⟩, fun ⟨hrigM, hrigN⟩ f hf ⟨x, y⟩ ↦ ?_⟩
  · let f := (compAutMulEquiv hE).symm ⟨fun _ ↦ 1, g⟩
    exact congrArg Prod.fst (hrig f (fun ⟨a, y⟩ hp ↦ by simp [f, hg a ⟨(a, y), hp, rfl⟩])
      (x, Classical.arbitrary N))
  · let w0 : TauCeti.PermutationWreathProduct (N ≃[L₂] N) (M ≃[L₁] M) M :=
      ⟨fun x ↦ if x = a then h else 1, 1⟩
    let f := (compAutMulEquiv hE).symm w0
    have hfS : ∀ p ∈ S, f p = p := fun ⟨x, z⟩ hp ↦ by
      simp only [f, compAutMulEquiv_symm_apply, w0]; split_ifs with hxa
      · subst hxa; simp [hh z hp]
      · rfl
    simpa [f, w0] using congrArg Prod.snd (hrig f hfS (a, y))
  · let w := compAutMulEquiv hE f
    have hfw (p : M × N) : f p = (w.right p.1, w.left (w.right p.1) p.2) :=
      congrFun (congrArg DFunLike.coe ((compAutMulEquiv hE).symm_apply_apply f).symm) p
    have hright : ∀ x' : M, w.right x' = x' := hrigM w.right (by
      rintro _ ⟨⟨a, z⟩, hp, rfl⟩; exact (Prod.mk.inj ((hfw (a, z)).symm.trans (hf (a, z) hp))).1)
    have hleft : ∀ y' : N, w.left x y' = y' := hrigN x (w.left x) (fun z hz ↦ by
      have h1 := (hfw (x, z)).symm.trans (hf (x, z) hz); rw [hright x] at h1
      exact congrArg Prod.snd h1)
    rw [hfw (x, y), hright x, hleft y]

/-- **Syntactic rigidity equivalence for compositions** (`M[N]` over `S`). -/
theorem isSyntacticallyRigidOver_comp_iff [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (S : Set (M × N)) :
    IsSyntacticallyRigidOver (L₁.sum L₂) (M × N) S ↔
      IsSyntacticallyRigidOver L₁ M (Prod.fst '' S) ∧
        ∀ a : M, IsSyntacticallyRigidOver L₂ N {y : N | (a, y) ∈ S} := by
  simp only [isSyntacticallyRigidOver_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h ↦ ⟨fun a ↦ fst_mem_dcl_of_mem_dcl_comp S (h (a, Classical.arbitrary N)),
      fun a b ↦ snd_mem_dcl_of_mem_dcl_comp S (h (a, b))⟩,
    fun ⟨hM, hN⟩ ⟨a, b⟩ ↦ pair_mem_dcl_comp hE S (hM a) (hN a b)⟩

/-- **Rigidity equivalence for compositions (`sem` and `synt`)**. -/
theorem isRigidOver_comp_iff [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (s : RigidityMode) (S : Set (M × N)) :
    IsRigidOver (L₁.sum L₂) (M × N) s S ↔
      IsRigidOver L₁ M s (Prod.fst '' S) ∧
        ∀ a : M, IsRigidOver L₂ N s {y : N | (a, y) ∈ S} := by
  cases s <;> simp [isSemanticallyRigidOver_comp_iff hE S, isSyntacticallyRigidOver_comp_iff hE S]

/-- Complete `1`-types over `∅` in an `$E$-definable` disjoint-language composition `M[N]`
factor into complete `1`-types over `∅` in `M` and `N`. -/
theorem sameTypeOver_comp_empty_iff [L₁.IsRelational] [L₂.IsRelational]
    [L₁.Structure M] [L₂.Structure N] [Nonempty N]
    (hE : IsEDefinableComposition L₁ L₂ M N) (a₁ a₂ : M) (b₁ b₂ : N) :
    (L₁.sum L₂).SameTypeOver ∅ (a₁, b₁) (a₂, b₂) ↔
      L₁.SameTypeOver ∅ a₁ a₂ ∧ L₂.SameTypeOver ∅ b₁ b₂ := by
  simp only [sameTypeOver_iff, elementarilyEquivalentOnTuples_iff]
  obtain ⟨φE, hφE⟩ := (isEDefinableComposition_iff_exists_formula (L₁ := L₁) (L₂ := L₂)
    (M := M) (N := N)).mp hE
  refine ⟨fun h ↦ ⟨fun ψ ↦ ?_, fun θ ↦ ?_⟩, fun ⟨ha, hb⟩ φ ↦ ?_⟩
  · let g : ↥(∅ : Set M) ⊕ Unit → ↥(∅ : Set (M × N)) ⊕ Unit := Sum.map (fun x ↦ x.2.elim) id
    have h1 := h (Formula.relabel g (liftLeftFormula φE ψ))
    rw [Formula.realize_relabel, Formula.realize_relabel, Formula.Realize, Formula.Realize,
      realize_liftLeftFormula hφE, realize_liftLeftFormula hφE] at h1
    have hc (a : M) (b : N) : Prod.fst ∘ (Sum.elim Subtype.val (fun _ : Unit ↦ (a, b)) ∘ g) =
        Sum.elim Subtype.val (fun _ : Unit ↦ a) := funext fun | .inl x => x.2.elim | .inr _ => rfl
    rwa [hc a₁ b₁, hc a₂ b₂, Subsingleton.elim (Prod.fst ∘ default) default] at h1
  · let gR : ↥(∅ : Set N) ⊕ Unit → ↥(∅ : Set (M × N)) ⊕ Unit := Sum.map (fun x ↦ x.2.elim) id
    let g : Unit ⊕ (↥(∅ : Set N) ⊕ Unit) → ↥(∅ : Set (M × N)) ⊕ Unit :=
      Sum.elim (fun _ ↦ .inr ()) gR
    have h2 := h (Formula.relabel g (liftRightFormula φE θ))
    have hg_eq (a : M) (b : N) : Sum.elim Subtype.val (fun _ : Unit ↦ (a, b)) ∘ g =
        Sum.elim (fun _ : Unit ↦ (a, b)) (Sum.elim Subtype.val (fun _ : Unit ↦ (a, b)) ∘ gR) :=
      funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
    rw [Formula.realize_relabel, Formula.realize_relabel, hg_eq a₁ b₁, hg_eq a₂ b₂,
      Formula.Realize, Formula.Realize, realize_liftRightFormula hφE θ (a₁, b₁) _
        (fun | .inl e => e.2.elim | .inr () => rfl) _ (fun j ↦ j.elim0),
      realize_liftRightFormula hφE θ (a₂, b₂) _
        (fun | .inl e => e.2.elim | .inr () => rfl) _ (fun j ↦ j.elim0)] at h2
    have hc (b : N) (a : M) : Prod.snd ∘ (Sum.elim Subtype.val (fun _ : Unit ↦ (a, b)) ∘ gR) =
        Sum.elim Subtype.val (fun _ : Unit ↦ b) := funext fun | .inl x => x.2.elim | .inr _ => rfl
    rwa [hc b₁ a₁, hc b₂ a₂, Subsingleton.elim (Prod.snd ∘ default) default] at h2
  · let α := ↥(∅ : Set (M × N)) ⊕ Unit; let cl : α ⊕ Fin 0 → Fin 1 := fun _ ↦ 0
    let a_vec (a : M) : α ⊕ Fin 0 → M :=
      Sum.elim (Sum.elim (fun x ↦ x.2.elim) (fun _ ↦ a)) Fin.elim0
    let b_vec (b : N) : α ⊕ Fin 0 → N :=
      Sum.elim (Sum.elim (fun x ↦ x.2.elim) (fun _ ↦ b)) Fin.elim0
    have hcl (a : M) (i j) : a_vec a i = a_vec a j ↔ cl i = cl j := by
      rcases i with (x | _) | j <;> [exact x.2.elim; skip; exact j.elim0]
      rcases j with (y | _) | j' <;> [exact y.2.elim; simp [cl, a_vec]; exact j'.elim0]
    have h0 (a : M) (b : N) : φ.Realize (Sum.elim Subtype.val (fun _ : Unit ↦ (a, b))) ↔
        BoundedFormula.Realize φ (fun x ↦ (a_vec a (.inl x), b_vec b (.inl x)))
          (fun j ↦ (a_vec a (.inr j), b_vec b (.inr j))) := by
      rw [show Sum.elim Subtype.val (fun _ : Unit ↦ (a, b)) = fun x : α ↦ (a_vec a (.inl x),
          b_vec b (.inl x)) from funext fun | .inl x => x.2.elim | .inr _ => rfl,
        formula_realize_comp_vec]
    rw [h0 a₁ b₁, h0 a₂ b₂, fvDecomp_sound φ cl (a_vec a₁) (b_vec b₁) (hcl a₁),
      fvDecomp_sound φ cl (a_vec a₂) (b_vec b₂) (hcl a₂)]
    refine exists_congr fun k ↦ and_congr ?_ (and_congr Iff.rfl (forall_congr' fun c ↦ ?_))
    · let g₁ : α → ↥(∅ : Set M) ⊕ Unit := Sum.map (fun x ↦ x.2.elim) id
      have hψ := ha (Formula.relabel g₁ ((fvDecomp φ cl).ψ k))
      simp only [Formula.realize_relabel] at hψ
      rwa [show Sum.elim Subtype.val (fun _ : Unit ↦ a₁) ∘ g₁ = a_vec a₁ ∘ Sum.inl from
          funext fun | .inl x => x.2.elim | .inr _ => rfl,
        show Sum.elim Subtype.val (fun _ : Unit ↦ a₂) ∘ g₁ = a_vec a₂ ∘ Sum.inl from
          funext fun | .inl x => x.2.elim | .inr _ => rfl] at hψ
    · let g₂ : {x : α ⊕ Fin 0 // cl x = c} → ↥(∅ : Set N) ⊕ Unit
        | ⟨.inl (.inl x), _⟩ => x.2.elim | ⟨.inl (.inr u), _⟩ => .inr u | ⟨.inr j, _⟩ => j.elim0
      have hθ := hb (Formula.relabel g₂ ((fvDecomp φ cl).θ k c))
      simp only [Formula.realize_relabel] at hθ
      have hc (b : N) : Sum.elim Subtype.val (fun _ : Unit ↦ b) ∘ g₂ =
          fun x : {x // cl x = c} ↦ b_vec b x.1 := funext fun
        | ⟨.inl (.inl x), _⟩ => x.2.elim | ⟨.inl (.inr _), _⟩ => rfl | ⟨.inr j, _⟩ => j.elim0
      rwa [hc b₁, hc b₂] at hθ
end Consequences
end FefermanVaught
end Papers.arxiv_2307_13228
