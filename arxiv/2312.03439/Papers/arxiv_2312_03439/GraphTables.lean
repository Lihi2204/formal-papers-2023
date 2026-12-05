module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.RootDecompositionMatrices
public import Papers.arxiv_2312_03439.StructureTables
import TauCeti.Algebra.Lie.Weights.Root.String
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.RootString
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.System
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.Vector
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# Chevalley Sign Realization and Picture 7 Root Digraphs for Type $F_4$

This module formalizes the bridge between `TauCeti.DynkinType.F4` and the all-positive Table 1
structure constants, constructs `f4GraphAllPosSignChoice` realizing `f4PosStructureConstant` on all
$48 \times 48$ root pairs, establishes the Table 1 bijections `f4Table1PosSubtypeEquiv` and
`f4Table1NegSubtypeEquiv` together with simple-root subsets `f4DeltaAll` and `f4DeltaBCD`, and
verifies the 34 directed weighted edges of Picture 7 for $G(F_4^-, \{a, b, c, d\})$ and
$G(F_4^-, \{b, c, d\})$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».f4GraphAllPosSignChoice` and
  `signedStructureConstant_f4GraphAllPosSignChoice`: the `ChevalleySignChoice` on `DynkinType.F4`
  realizing `f4PosStructureConstant` on all $48 \times 48$ root pairs.
* `Papers.«arxiv-2312.03439».f4Table1PosSubtypeEquiv`, `f4Table1NegSubtypeEquiv`, `f4DeltaAll`, and
  `f4DeltaBCD`: bijections between Table 1 indices `Fin 24` and `posRootsSubtype` /
  `negRootsSubtype` of `DynkinType.F4`, and simple-root subsets $\{a, b, c, d\}$ and $\{b, c, d\}$.
* `Papers.«arxiv-2312.03439».f4Picture7Edges`, `mem_f4Picture7Edges_iff`,
  `negRootDigraph_adj_f4DeltaAll_iff`, and `negRootDigraph_adj_f4DeltaBCD_iff`: the 34 directed
  weighted edges of Picture 7 characterizing $G(F_4^-, \{a, b, c, d\})$ and $G(F_4^-, \{b, c, d\})$.

## Source correspondence

* §3.2, Picture 7 (lines 5638–5734 of `arXiv:2312.03439v1`): $G(F_4^-, \{a, b, c, d\})$ and its
  subgraph $G(F_4^-, \{b, c, d\})$ (lines 5925–5926).
-/

public section

namespace Papers.arxiv_2312_03439

open TauCeti TauCeti.DynkinType
open scoped Papers.arxiv_2312_03439

local notation "scDatum" => DynkinType.simplyConnectedRootDatum
local notation "scBase" => DynkinType.simplyConnectedBase

/-! ### 1. Bridge Between `DynkinType.F4` and Table 1 All-Positive Structure Constants -/

private theorem cast_symm_cast (α : Fin F4.numRoots) :
    Fin.cast numRoots_F4.symm (Fin.cast numRoots_F4 α) = α :=
  Fin.ext rfl

private theorem cast_cast_symm (α : Fin 48) :
    Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm α) = α :=
  Fin.ext rfl

private theorem f4_rootDatum_bridge :
    (∀ α β γ : Fin 48, (scDatum F4 valid_F4).root α =
        (scDatum F4 valid_F4).root β + (scDatum F4 valid_F4).root γ ↔
        f4Root α = f4Root β + f4Root γ) ∧
      (∀ α β : Fin 48, (scDatum F4 valid_F4).root α + (scDatum F4 valid_F4).root β ∈
          Set.range (scDatum F4 valid_F4).root ↔ f4Root α + f4Root β ∈ Set.range f4Root) ∧
      (∀ α : Fin 48, (scDatum F4 valid_F4).reflectionPerm α α = f4OppositeRootIndex α) ∧
      (∀ α β : Fin 48,
        (scDatum F4 valid_F4).chainBotCoeff α β = f4SimplyConnectedRootDatum.chainBotCoeff α β) ∧
      (∀ i : Fin 48, (scBase F4 valid_F4).height i = f4SimplyConnectedBase.height i) ∧
      (∀ α β : Fin 48, (scDatum F4 valid_F4).pairing α β = f4Root α ⬝ᵥ f4Coroot β) := by
  have aux : ∀ (P₁ P₂ : RootDatum (Fin 48) (Fin 4 → ℤ) (Fin 4 → ℤ)) (hP : P₁ = P₂)
      (b₁ : P₁.Base) (b₂ : P₂.Base) (hb : Eq.mp (congrArg (fun P ↦ P.Base) hP) b₁ = b₂)
      (h2 : P₂ = f4SimplyConnectedRootDatum),
      (∀ α β γ : Fin 48, P₁.root α = P₁.root β + P₁.root γ ↔ f4Root α = f4Root β + f4Root γ) ∧
      (∀ α β : Fin 48, P₁.root α + P₁.root β ∈ Set.range P₁.root ↔
        f4Root α + f4Root β ∈ Set.range f4Root) ∧
      (∀ α : Fin 48, P₁.reflectionPerm α α = f4OppositeRootIndex α) ∧
      (∀ α β : Fin 48, P₁.chainBotCoeff α β = f4SimplyConnectedRootDatum.chainBotCoeff α β) ∧
      (∀ i : Fin 48, b₁.height i = b₂.height i) ∧
      (∀ α β : Fin 48, P₁.pairing α β = f4Root α ⬝ᵥ f4Coroot β) := by
    intro P₁ P₂ hP b₁ b₂ hb h2
    subst hP; subst hb
    exact ⟨fun _ _ _ ↦ by rw [h2, f4SimplyConnectedRootDatum_root],
      fun _ _ ↦ by rw [h2, f4SimplyConnectedRootDatum_root],
      fun α ↦ by rw [h2]; exact (f4OppositeRootIndex_eq_reflectionPerm α).symm,
      fun _ _ ↦ by rw [h2], fun _ ↦ rfl,
      fun α β ↦ by rw [h2]; exact f4SimplyConnectedRootDatum_pairing α β⟩
  exact aux (scDatum F4 valid_F4) f4SimplyConnectedRootDatum (simplyConnectedRootDatum_F4 valid_F4)
    (scBase F4 valid_F4) f4SimplyConnectedBase (simplyConnectedBase_F4 valid_F4) rfl

/-- Root addition in `F4.simplyConnectedRootDatum` corresponds to addition of `f4Root` along
`Fin.cast numRoots_F4`. -/
theorem f4_root_eq_add_iff {α β γ : Fin F4.numRoots} :
    (scDatum F4 valid_F4).root α = (scDatum F4 valid_F4).root β + (scDatum F4 valid_F4).root γ ↔
      f4Root (Fin.cast numRoots_F4 α) =
        f4Root (Fin.cast numRoots_F4 β) + f4Root (Fin.cast numRoots_F4 γ) :=
  f4_rootDatum_bridge.1 (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β) (Fin.cast numRoots_F4 γ)

private theorem f4_root_add_mem_range_iff {α β : Fin F4.numRoots} :
    (scDatum F4 valid_F4).root α + (scDatum F4 valid_F4).root β ∈
        Set.range (scDatum F4 valid_F4).root ↔
      f4Root (Fin.cast numRoots_F4 α) + f4Root (Fin.cast numRoots_F4 β) ∈ Set.range f4Root :=
  f4_rootDatum_bridge.2.1 (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β)

/-- Self-reflection permutation on `F4.simplyConnectedRootDatum` corresponds to
`f4OppositeRootIndex`. -/
theorem f4_reflectionPerm_self (α : Fin F4.numRoots) :
    (scDatum F4 valid_F4).reflectionPerm α α =
      Fin.cast numRoots_F4.symm (f4OppositeRootIndex (Fin.cast numRoots_F4 α)) :=
  Fin.ext (congrArg Fin.val (f4_rootDatum_bridge.2.2.1 (Fin.cast numRoots_F4 α)))

private theorem f4_chainBotCoeff_eq (α β : Fin F4.numRoots) :
    (scDatum F4 valid_F4).chainBotCoeff α β =
      f4SimplyConnectedRootDatum.chainBotCoeff (Fin.cast numRoots_F4 α)
        (Fin.cast numRoots_F4 β) :=
  f4_rootDatum_bridge.2.2.2.1 (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β)

private theorem f4_height_eq (i : Fin F4.numRoots) :
    (scBase F4 valid_F4).height i = f4SimplyConnectedBase.height (Fin.cast numRoots_F4 i) :=
  f4_rootDatum_bridge.2.2.2.2.1 (Fin.cast numRoots_F4 i)

/-- Cartan pairing in `F4.simplyConnectedRootDatum` agrees with `f4Root · ⬝ᵥ f4Coroot ·`. -/
theorem f4_pairing_eq (α β : Fin F4.numRoots) :
    (scDatum F4 valid_F4).pairing α β =
      f4Root (Fin.cast numRoots_F4 α) ⬝ᵥ f4Coroot (Fin.cast numRoots_F4 β) :=
  f4_rootDatum_bridge.2.2.2.2.2 (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β)

private theorem rootAdd_F4_eq_f4AddRoot (α β : Fin F4.numRoots) :
    rootAdd? F4 valid_F4 α β =
      (f4AddRoot (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β)).map
        (Fin.cast numRoots_F4.symm) := by
  cases h : f4AddRoot (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β) with
  | none =>
    simp only [Option.map_none]
    exact rootAdd?_eq_none_iff.mpr
      (mt f4_root_add_mem_range_iff.mp ((f4AddRoot_eq_none_iff _ _).mp h))
  | some γ =>
    simp only [Option.map_some]
    refine rootAdd?_eq_some_iff.mpr (f4_root_eq_add_iff.mpr ?_)
    rw [cast_cast_symm]
    exact (f4AddRoot_eq_some_iff _ _ _).mp h

/-- On `Fin 48`, `f4OppositeRootIndex α` equals `α + 24`. -/
theorem f4OppositeRootIndex_eq_add_twentyFour (α : Fin 48) :
    f4OppositeRootIndex α = α + 24 := by
  rw [f4OppositeRootIndex_eq_reflectionPerm, f4SimplyConnectedRootDatum_reflectionPerm]
  revert α; decide

private theorem f4OppositeRootIndex_lt_twentyFour_iff (α : Fin 48) :
    (f4OppositeRootIndex α).1 < 24 ↔ 24 ≤ α.1 := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; revert α; decide

/-- Applying `f4OppositeRootIndex` negates `f4Root`. -/
theorem f4Root_opposite (α : Fin 48) : f4Root (f4OppositeRootIndex α) = -f4Root α := by
  rw [← f4SimplyConnectedRootDatum_root, f4OppositeRootIndex_eq_reflectionPerm,
    f4SimplyConnectedRootDatum.root_reflectionPerm,
    f4SimplyConnectedRootDatum.reflection_apply_self, f4SimplyConnectedRootDatum_root]

private theorem f4_isPos_iff_lt (i : Fin F4.numRoots) :
    (scBase F4 valid_F4).IsPos i ↔ i.1 < 24 := by
  rw [RootPairing.Base.isPos_iff (b := scBase F4 valid_F4), f4_height_eq,
    ← RootPairing.Base.isPos_iff (b := f4SimplyConnectedBase), f4SimplyConnectedBase_isPos_iff_lt]
  rfl

private theorem mem_posRoots_F4_iff (i : Fin F4.numRoots) :
    i ∈ posRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) ↔ i.1 < 24 :=
  (mem_posRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) i).trans (f4_isPos_iff_lt i)

private theorem mem_negRoots_F4_iff (i : Fin F4.numRoots) :
    i ∈ negRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) ↔ 24 ≤ i.1 :=
  (mem_negRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) i).trans
    ((not_congr (f4_isPos_iff_lt i)).trans not_lt)

private theorem dynkin_structureConstant_mul_opp {t : DynkinType} {ht : t.Valid}
    {α β γ : Fin t.numRoots}
    (hγ : (scDatum t ht).root γ = (scDatum t ht).root α + (scDatum t ht).root β) :
    t.structureConstant ht α β *
        t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ =
      ((scDatum t ht).chainTopCoeff α β * ((scDatum t ht).chainBotCoeff α β + 1) : ℕ) := by
  let H := t.cartanSubalgebra ht
  let L := t.lieAlgebra ht
  let wα : LieModule.Weight ℚ H L := t.rootEquiv ht α
  let wβ : LieModule.Weight ℚ H L := t.rootEquiv ht β
  have hβ_sum : (scDatum t ht).root β =
      (scDatum t ht).root ((scDatum t ht).reflectionPerm α α) + (scDatum t ht).root γ := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hγ]; abel
  have hlie₁ : ⁅t.chevalleySystem ht α, t.chevalleySystem ht β⁆ =
      (t.structureConstant ht α β : ℚ) • t.chevalleySystem ht γ := by
    rw [Int.cast_smul_eq_zsmul]; exact t.lie_chevalleySystem_eq_structureConstant_zsmul hγ
  have hlie₂ :
      ⁅t.chevalleySystem ht ((scDatum t ht).reflectionPerm α α), t.chevalleySystem ht γ⁆ =
        (t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ : ℚ) •
          t.chevalleySystem ht β := by
    rw [Int.cast_smul_eq_zsmul]; exact t.lie_chevalleySystem_eq_structureConstant_zsmul hβ_sum
  have hf_mem : t.chevalleySystem ht ((scDatum t ht).reflectionPerm α α) ∈
      LieAlgebra.rootSpace H (-wα) := by
    have hmem := t.chevalleySystem_mem_rootSpace ht ((scDatum t ht).reflectionPerm α α)
    rwa [rootEquiv_reflectionPerm_self] at hmem
  have hmul_rat :
      (t.structureConstant ht α β : ℚ) *
          (t.structureConstant ht ((scDatum t ht).reflectionPerm α α) γ : ℚ) =
        (LieModule.chainTopCoeff (wα : H → ℚ) wβ *
          (LieModule.chainBotCoeff (wα : H → ℚ) wβ + 1) : ℕ) :=
    mul_eq_of_lie_eq_smul
      (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht α))
      (LieSubalgebra.isNonZero_coe_root (t.rootEquiv ht β))
      (t.isSl2Triple_chevalleySystem ht α) (t.chevalleySystem_mem_rootSpace ht α) hf_mem
      (t.chevalleySystem_mem_rootSpace ht β) (t.isSl2Triple_chevalleySystem ht β).e_ne_zero
      hlie₁ hlie₂
  have hadd_rat :
      (LieAlgebra.IsKilling.rootSystem H).root (t.rootEquiv ht α) +
        (LieAlgebra.IsKilling.rootSystem H).root (t.rootEquiv ht β) ∈
        Set.range (LieAlgebra.IsKilling.rootSystem H).root := by
    refine ⟨t.rootEquiv ht γ, ?_⟩
    ext x
    simpa only [LieAlgebra.IsKilling.rootSystem_root_apply, LinearMap.add_apply,
      LieModule.Weight.toLinear_apply, Pi.add_apply] using
      congrFun (coe_rootEquiv_eq_add_iff.2 hγ) x
  have hlin : LinearIndependent ℚ ![(wα : Module.Dual ℚ H), (wβ : Module.Dual ℚ H)] := by
    simpa only [LieAlgebra.IsKilling.rootSystem_root_apply] using
      (LieAlgebra.IsKilling.rootSystem H).linearIndependent_of_add_mem_range_root' hadd_rat
  have htop_lie : LieModule.chainTopCoeff (wα : H → ℚ) wβ =
      (LieAlgebra.IsKilling.rootSystem H).chainTopCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) :=
    (rootSystem_chainCoeffs_eq (a := wα) (b := wβ) hlin).1.symm
  have htop_rat :
      (LieAlgebra.IsKilling.rootSystem H).chainTopCoeff (t.rootEquiv ht α) (t.rootEquiv ht β) =
        (scDatum t ht).chainTopCoeff α β := by
    rw [rootEquiv_eq_indexEquiv,
      (t.rationalRootSystemEquiv ht).toHom.chainTopCoeff_indexEquiv α β,
      chainTopCoeff_rationalRootSystem]
  have hbot_lie : LieModule.chainBotCoeff (wα : H → ℚ) wβ = (scDatum t ht).chainBotCoeff α β :=
    t.chainBotCoeff_rootEquiv ⟨γ, hγ⟩
  rw [htop_lie, htop_rat, hbot_lie] at hmul_rat
  exact_mod_cast hmul_rat

private def f4PosSCFast (α β : Fin 48) : ℤ :=
  let i := f4PosToLex ⟨α.1 % 24, Nat.mod_lt _ (by decide)⟩
  let j := f4PosToLex ⟨β.1 % 24, Nat.mod_lt _ (by decide)⟩
  if α.1 < 24 then
    if β.1 < 24 then f4Table5 i j
    else if i ≤ j then f4Table6 i j else f4Table6 j i
  else if β.1 < 24 then
    if j ≤ i then -f4Table6 j i else -f4Table6 i j
  else -f4Table5 i j

private theorem f4PosSCFast_pos_pos (i j : Fin 24) :
    f4PosSCFast (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) =
      f4Table5 i j := by fin_cases i <;> (revert j; decide)

private theorem f4PosSCFast_pos_neg (i j : Fin 24) (hij : i < j) :
    f4PosSCFast (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) =
      f4Table6 i j := by fin_cases i <;> (revert j hij; decide)

private theorem f4PosSCFast_diag_pos_neg (i : Fin 24) :
    f4PosSCFast (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat i 24)) = 0 := by
  revert i; decide

private theorem f4PosSCFast_skew (α β : Fin 48) : f4PosSCFast β α = -f4PosSCFast α β := by
  fin_cases α <;> (revert β; decide)

private theorem f4PosSCFast_opposite (α β : Fin 48) :
    f4PosSCFast (f4OppositeRootIndex α) (f4OppositeRootIndex β) = -f4PosSCFast α β := by
  rw [f4OppositeRootIndex_eq_add_twentyFour, f4OppositeRootIndex_eq_add_twentyFour]
  fin_cases α <;> (revert β; decide)

private theorem f4PosSCFast_eq (α β : Fin 48) :
    f4PosSCFast α β = f4PosStructureConstant α β := by
  have hcast : ∀ x : Fin 48, (∃ i : Fin 24, x = f4LexEquiv (Fin.castAdd 24 i)) ∨
      (∃ i : Fin 24, x = f4LexEquiv (Fin.addNat i 24)) := by
    intro x
    rcases lt_or_ge (f4LexEquiv.symm x).1 24 with hx | hx
    · refine Or.inl ⟨⟨(f4LexEquiv.symm x).1, hx⟩, ?_⟩
      exact (f4LexEquiv.apply_symm_apply x).symm
    · refine Or.inr ⟨⟨(f4LexEquiv.symm x).1 - 24, by omega⟩, ?_⟩
      have h : Fin.addNat ⟨(f4LexEquiv.symm x).1 - 24, by omega⟩ 24 = f4LexEquiv.symm x :=
        Fin.ext (by simp; omega)
      rw [h, Equiv.apply_symm_apply]
  have hpos_neg : ∀ i j : Fin 24,
      f4PosSCFast (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) =
        f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [f4PosSCFast_pos_neg i j hij, f4PosStructureConstant_pos_neg i j hij]
    · have hadd : f4AddRoot (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat i 24)) =
          none := by
        rw [← f4OppositeRootIndex_f4LexEquiv_castAdd, f4AddRoot_eq_none_iff, f4Root_opposite,
          add_neg_cancel]
        intro ⟨γ, hγ⟩
        have h0 := f4SimplyConnectedRootDatum.ne_zero γ
        rw [f4SimplyConnectedRootDatum_root, hγ] at h0; exact h0 rfl
      rw [f4PosSCFast_diag_pos_neg, f4PosStructureConstant_eq_zero_of_add_none _ _ hadd]
    · calc
        f4PosSCFast (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24))
          = -f4PosSCFast (f4OppositeRootIndex (f4LexEquiv (Fin.castAdd 24 i)))
              (f4OppositeRootIndex (f4LexEquiv (Fin.addNat j 24))) := by
            rw [f4PosSCFast_opposite, neg_neg]
        _ = -f4PosSCFast (f4LexEquiv (Fin.addNat i 24)) (f4LexEquiv (Fin.castAdd 24 j)) := by
            rw [f4OppositeRootIndex_f4LexEquiv_castAdd, f4OppositeRootIndex_f4LexEquiv_addNat]
        _ = f4PosSCFast (f4LexEquiv (Fin.castAdd 24 j)) (f4LexEquiv (Fin.addNat i 24)) := by
            rw [f4PosSCFast_skew, neg_neg]
        _ = f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 j))
              (f4LexEquiv (Fin.addNat i 24)) := by
            rw [f4PosSCFast_pos_neg j i hji, f4PosStructureConstant_pos_neg j i hji]
        _ = -f4PosStructureConstant (f4LexEquiv (Fin.addNat i 24))
              (f4LexEquiv (Fin.castAdd 24 j)) := by
            rw [f4PosStructureConstant_skew]
        _ = -f4PosStructureConstant (f4OppositeRootIndex (f4LexEquiv (Fin.castAdd 24 i)))
              (f4OppositeRootIndex (f4LexEquiv (Fin.addNat j 24))) := by
            rw [f4OppositeRootIndex_f4LexEquiv_castAdd, f4OppositeRootIndex_f4LexEquiv_addNat]
        _ = f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 i))
              (f4LexEquiv (Fin.addNat j 24)) := by
            rw [f4PosStructureConstant_opposite, neg_neg]
  rcases hcast α with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcast β with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [f4PosSCFast_pos_pos, f4PosStructureConstant_pos_pos]
  · exact hpos_neg i j
  · rw [f4PosSCFast_skew, f4PosStructureConstant_skew, hpos_neg j i]
  · rw [← f4OppositeRootIndex_f4LexEquiv_castAdd i, ← f4OppositeRootIndex_f4LexEquiv_castAdd j,
      f4PosSCFast_opposite, f4PosStructureConstant_opposite, f4PosSCFast_pos_pos,
      f4PosStructureConstant_pos_pos]

private def f4LenFast : Fin 48 → ℤ :=
  ![2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2,
    2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2]

private theorem f4LenFast_eq (α : Fin 48) : f4LenFast α = f4Length α := by rw [f4Length_def]; rfl

private theorem f4_chainTop_length_identity {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    (|f4PosStructureConstant β α| - 1 - f4Root α ⬝ᵥ f4Coroot β) * f4Length γ =
      |f4PosStructureConstant β α| * f4Length α := by
  have hc : ∀ x y : Fin 48, (match f4AddRoot x y with
      | some z => (|f4PosSCFast y x| - 1 - f4Root x ⬝ᵥ f4Coroot y) * f4LenFast z ==
          |f4PosSCFast y x| * f4LenFast x
      | none => true) = true := by intro x y; fin_cases x <;> (revert y; decide)
  have hxy := hc α β; rw [h, beq_iff_eq, f4PosSCFast_eq, f4LenFast_eq, f4LenFast_eq] at hxy
  exact hxy

private noncomputable def f4TauSc (x y : Fin 48) : ℤ :=
  F4.structureConstant valid_F4 (Fin.cast numRoots_F4.symm x) (Fin.cast numRoots_F4.symm y)

private theorem f4_structureConstant_cyclic {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    f4TauSc α β * f4Length α = f4TauSc β (f4OppositeRootIndex γ) * f4Length γ := by
  let α' := Fin.cast numRoots_F4.symm α
  let β' := Fin.cast numRoots_F4.symm β
  let γ' := Fin.cast numRoots_F4.symm γ
  have hroot : (scDatum F4 valid_F4).root γ' =
      (scDatum F4 valid_F4).root β' + (scDatum F4 valid_F4).root α' :=
    f4_root_eq_add_iff.mpr (by
      rw [cast_cast_symm, cast_cast_symm, cast_cast_symm]
      exact ((f4AddRoot_eq_some_iff α β γ).mp h).trans (add_comm _ _))
  have habs : |f4PosStructureConstant β α| =
      (f4SimplyConnectedRootDatum.chainBotCoeff β α : ℤ) + 1 := by
    simpa [f4StructureConstant_allOnes] using
      abs_f4StructureConstant_of_add_some ExtraspecialSigns.allOnes ((f4AddRoot_comm β α).trans h)
  have hbot : ((scDatum F4 valid_F4).chainBotCoeff β' α' : ℤ) + 1 =
      |f4PosStructureConstant β α| := by
    rw [f4_chainBotCoeff_eq, cast_cast_symm, cast_cast_symm]; exact habs.symm
  have := F4.isReduced_simplyConnectedRootDatum valid_F4
  have hpq := (scDatum F4 valid_F4).chainBotCoeff_sub_chainTopCoeff
    ((scDatum F4 valid_F4).linearIndependent_of_add_mem_range_root' ⟨γ', hroot⟩)
  have hpair : (scDatum F4 valid_F4).pairingIn ℤ α' β' = f4Root α ⬝ᵥ f4Coroot β := by
    have ha : (scDatum F4 valid_F4).pairingIn ℤ α' β' = (scDatum F4 valid_F4).pairing α' β' :=
      (scDatum F4 valid_F4).algebraMap_pairingIn ℤ α' β'
    rw [ha, f4_pairing_eq, cast_cast_symm, cast_cast_symm]
  have htop : ((scDatum F4 valid_F4).chainTopCoeff β' α' : ℤ) =
      |f4PosStructureConstant β α| - 1 - f4Root α ⬝ᵥ f4Coroot β := by omega
  let N₁ : ℤ := F4.structureConstant valid_F4 β' α'
  let N₂ : ℤ := F4.structureConstant valid_F4 ((scDatum F4 valid_F4).reflectionPerm β' β') γ'
  have hN₁_ne : N₁ ≠ 0 := structureConstant_ne_zero ⟨γ', hroot⟩
  have hN₁_sq : N₁ * N₁ = |f4PosStructureConstant β α| * |f4PosStructureConstant β α| := by
    rcases structureConstant_eq_natCast_or_eq_neg_natCast (t := F4) (ht := valid_F4)
        ⟨γ', hroot⟩ with h1 | h1
    · dsimp only [N₁]; rw [h1, Nat.cast_add, Nat.cast_one, hbot]
    · dsimp only [N₁]; rw [h1, Nat.cast_add, Nat.cast_one, hbot]; ring
  have hN₁N₂ : N₁ * N₂ =
      (|f4PosStructureConstant β α| - 1 - f4Root α ⬝ᵥ f4Coroot β) *
        |f4PosStructureConstant β α| := by
    dsimp only [N₁, N₂]; rw [dynkin_structureConstant_mul_opp hroot]; push_cast; rw [htop, hbot]
  have hN₂_len : N₂ * f4Length γ = N₁ * f4Length α := by
    apply mul_left_cancel₀ hN₁_ne
    calc
      N₁ * (N₂ * f4Length γ) = |f4PosStructureConstant β α| *
            ((|f4PosStructureConstant β α| - 1 - f4Root α ⬝ᵥ f4Coroot β) * f4Length γ) := by
        rw [← mul_assoc, hN₁N₂]; ring
      _ = N₁ * (N₁ * f4Length α) := by
        rw [f4_chainTop_length_identity h, ← mul_assoc, ← hN₁_sq, mul_assoc]
  have hopp_N₂ : N₂ = -f4TauSc β (f4OppositeRootIndex γ) := by
    have hinvol := reflectionPerm_self_involutive (scDatum F4 valid_F4) γ'
    conv_lhs => dsimp only [N₂]; rw [← hinvol]
    rw [structureConstant_reflectionPerm_self_reflectionPerm_self]
    dsimp only
    rw [f4_reflectionPerm_self, cast_cast_symm]
    rfl
  have hN₁_eq : N₁ = -f4TauSc α β := structureConstant_skew α' β'
  rw [hopp_N₂, hN₁_eq] at hN₂_len
  linarith

private def jacobiTerm (M : Fin 48 → Fin 48 → ℤ) (α β δ : Fin 48) : ℤ :=
  match f4AddRoot β δ with | some μ => M β δ * M α μ | none => 0

private theorem chevalley_double_bracket_eq {α β δ ω : Fin 48}
    (hbd_opp : δ ≠ f4OppositeRootIndex β)
    (hω : (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm ω) =
      (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm α) +
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm β) +
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm δ)) :
    ⁅F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm α),
        ⁅F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm β),
          F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm δ)⁆⁆ =
      jacobiTerm f4TauSc α β δ • F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm ω) := by
  let α' := Fin.cast numRoots_F4.symm α
  let β' := Fin.cast numRoots_F4.symm β
  let δ' := Fin.cast numRoots_F4.symm δ
  let ω' := Fin.cast numRoots_F4.symm ω
  dsimp only [jacobiTerm]
  cases hbd : f4AddRoot β δ with
  | none =>
    have hnotmem : (scDatum F4 valid_F4).root β' + (scDatum F4 valid_F4).root δ' ∉
        Set.range (scDatum F4 valid_F4).root :=
      mt f4_root_add_mem_range_iff.mp (by
        rw [cast_cast_symm, cast_cast_symm]; exact (f4AddRoot_eq_none_iff β δ).mp hbd)
    have hne0 : (scDatum F4 valid_F4).root β' + (scDatum F4 valid_F4).root δ' ≠ 0 := by
      intro h0
      have hopp : (scDatum F4 valid_F4).root δ' =
          (scDatum F4 valid_F4).root ((scDatum F4 valid_F4).reflectionPerm β' β') := by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
        exact eq_neg_of_add_eq_zero_right h0
      have hδ' : δ' = (scDatum F4 valid_F4).reflectionPerm β' β' :=
        (scDatum F4 valid_F4).root.injective hopp
      rw [f4_reflectionPerm_self, cast_cast_symm] at hδ'
      exact hbd_opp ((cast_cast_symm δ).symm.trans
        ((congrArg (Fin.cast numRoots_F4) hδ').trans (cast_cast_symm _)))
    rw [F4.lie_chevalleySystem_eq_zero hnotmem hne0, lie_zero, zero_smul]
  | some μ =>
    dsimp only
    let μ' := Fin.cast numRoots_F4.symm μ
    have hμ : (scDatum F4 valid_F4).root μ' =
        (scDatum F4 valid_F4).root β' + (scDatum F4 valid_F4).root δ' :=
      f4_root_eq_add_iff.mpr (by
        rw [cast_cast_symm, cast_cast_symm, cast_cast_symm]
        exact (f4AddRoot_eq_some_iff β δ μ).mp hbd)
    have hαμ : (scDatum F4 valid_F4).root ω' =
        (scDatum F4 valid_F4).root α' + (scDatum F4 valid_F4).root μ' := by rw [hω, hμ]; abel
    rw [F4.lie_chevalleySystem_eq_structureConstant_zsmul hμ, lie_zsmul,
      F4.lie_chevalleySystem_eq_structureConstant_zsmul hαμ, smul_smul]
    rfl

private theorem f4_structureConstant_jacobi {α β δ γ ω : Fin 48}
    (hab_opp : β ≠ f4OppositeRootIndex α) (hbd_opp : δ ≠ f4OppositeRootIndex β)
    (hda_opp : α ≠ f4OppositeRootIndex δ)
    (hγ : f4AddRoot α β = some γ) (hω : f4AddRoot γ δ = some ω) :
    jacobiTerm f4TauSc α β δ + jacobiTerm f4TauSc β δ α + jacobiTerm f4TauSc δ α β = 0 := by
  have hω' : f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm ω)) =
      f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm γ)) +
        f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm δ)) := by
    rw [cast_cast_symm, cast_cast_symm, cast_cast_symm]
    exact (f4AddRoot_eq_some_iff γ δ ω).mp hω
  have hγ' : f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm γ)) =
      f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm α)) +
        f4Root (Fin.cast numRoots_F4 (Fin.cast numRoots_F4.symm β)) := by
    rw [cast_cast_symm, cast_cast_symm, cast_cast_symm]
    exact (f4AddRoot_eq_some_iff α β γ).mp hγ
  have hsum1 : (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm ω) =
      (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm α) +
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm β) +
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm δ) := by
    rw [f4_root_eq_add_iff.mpr hω', f4_root_eq_add_iff.mpr hγ']
  let x := F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm α)
  let y := F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm β)
  let z := F4.chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm δ)
  have hjac_vec : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
    rw [leibniz_lie x y z, ← lie_skew x z, ← lie_skew z ⁅x, y⁆, lie_neg]; abel
  rw [chevalley_double_bracket_eq hbd_opp hsum1,
    chevalley_double_bracket_eq hda_opp (by rw [hsum1]; abel),
    chevalley_double_bracket_eq hab_opp (by rw [hsum1]; abel),
    ← add_smul, ← add_smul, ← Int.cast_smul_eq_zsmul ℚ] at hjac_vec
  exact Int.cast_eq_zero.mp ((smul_eq_zero.mp hjac_vec).resolve_right
    (F4.isSl2Triple_chevalleySystem valid_F4 (Fin.cast numRoots_F4.symm ω)).e_ne_zero)

private noncomputable def f4GraphPinnedSigns : ExtraspecialSigns :=
  ExtraspecialSigns.getEquiv.symm fun k ↦
    let p := f4ExtraspecialPairAt k
    if 0 < f4TauSc (f4LexEquiv (Fin.castAdd 24 p.1)) (f4LexEquiv (Fin.castAdd 24 p.2)) then 1
    else -1

private theorem f4ExtraspecialPair_pos_some_mask (k : Fin 20) :
    0 < f4PosStructureConstant
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) ∧
      (f4AddRoot
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2))).isSome = true ∧
      (List.finRange 20).filter (fun m ↦ (coboundaryMask
          (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
          (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2))).getLsbD m.1) = [k] := by
  revert k; decide

private theorem f4_structureConstant_eq_pinned_on_extraspecial (k : Fin 20) :
    f4TauSc (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) =
      f4StructureConstant f4GraphPinnedSigns
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
        (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) := by
  let α := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1)
  let β := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)
  obtain ⟨hpos, hsome, hmask⟩ := f4ExtraspecialPair_pos_some_mask k
  obtain ⟨γ, hγ⟩ := Option.isSome_iff_exists.mp hsome
  have hroot : (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm γ) =
      (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm α) +
        (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm β) :=
    f4_root_eq_add_iff.mpr (by
      rw [cast_cast_symm, cast_cast_symm, cast_cast_symm]
      exact (f4AddRoot_eq_some_iff α β γ).mp hγ)
  have habs := abs_f4StructureConstant_of_add_some ExtraspecialSigns.allOnes hγ
  rw [f4StructureConstant_allOnes, abs_of_pos hpos] at habs
  have hbot : (((scDatum F4 valid_F4).chainBotCoeff (Fin.cast numRoots_F4.symm α)
      (Fin.cast numRoots_F4.symm β) + 1 : ℕ) : ℤ) = f4PosStructureConstant α β := by
    rw [Nat.cast_add, Nat.cast_one, f4_chainBotCoeff_eq, cast_cast_symm, cast_cast_symm, ← habs]
  rw [f4StructureConstant_eq_evalMask, ExtraspecialSigns.evalMask_eq_evalList, hmask,
    ExtraspecialSigns.evalList_cons, ExtraspecialSigns.evalList_nil, mul_one,
    f4GraphPinnedSigns, ExtraspecialSigns.get_getEquiv_symm]
  change f4TauSc α β =
    ((if 0 < f4TauSc α β then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) * f4PosStructureConstant α β
  rcases structureConstant_eq_natCast_or_eq_neg_natCast (t := F4) (ht := valid_F4)
      ⟨Fin.cast numRoots_F4.symm γ, hroot⟩ with h1 | h1
  · change f4TauSc α β = _ at h1
    rw [hbot] at h1
    rw [h1]
    split_ifs with hc
    · simp
    · exact absurd hpos hc
  · change f4TauSc α β = _ at h1
    rw [hbot] at h1
    rw [h1]
    split_ifs with hc
    · omega
    · simp

private theorem f4PosStructureConstant_cyclic {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    f4PosStructureConstant α β * f4Length α =
      f4PosStructureConstant β (f4OppositeRootIndex γ) * f4Length γ := by
  have hc : ∀ x y : Fin 48, (match f4AddRoot x y with
      | some z => f4PosSCFast x y * f4LenFast x == f4PosSCFast y (z + 24) * f4LenFast z
      | none => true) = true := by intro x y; fin_cases x <;> (revert y; decide)
  have hxy := hc α β
  rw [h, beq_iff_eq, f4PosSCFast_eq, f4PosSCFast_eq, f4LenFast_eq, f4LenFast_eq,
    ← f4OppositeRootIndex_eq_add_twentyFour] at hxy
  exact hxy

private theorem f4StructureConstant_cyclic (s : ExtraspecialSigns) {α β γ : Fin 48}
    (h : f4AddRoot α β = some γ) :
    f4StructureConstant s α β * f4Length α =
      f4StructureConstant s β (f4OppositeRootIndex γ) * f4Length γ := by
  have hbg : f4AddRoot β (f4OppositeRootIndex γ) = some (f4OppositeRootIndex α) := by
    rw [f4AddRoot_eq_some_iff] at h ⊢; rw [f4Root_opposite, f4Root_opposite, h]; abel
  rw [f4StructureConstant_of_add_some s h, f4StructureConstant_of_add_some s hbg,
    ExtraspecialSigns.rootSign_opposite, ExtraspecialSigns.rootSign_opposite]
  have hc := f4PosStructureConstant_cyclic h
  linear_combination (s.rootSign α : ℤ) * (s.rootSign β : ℤ) * (s.rootSign γ : ℤ) * hc

private theorem jacobiTerm_f4StructureConstant (s : ExtraspecialSigns) {α β δ ω : Fin 48}
    (hω : f4Root ω = f4Root α + f4Root β + f4Root δ) :
    jacobiTerm (f4StructureConstant s) α β δ =
      (s.rootSign α : ℤ) * (s.rootSign β : ℤ) * (s.rootSign δ : ℤ) * (s.rootSign ω : ℤ) *
        jacobiTerm f4PosStructureConstant α β δ := by
  dsimp only [jacobiTerm]
  cases hbd : f4AddRoot β δ with
  | none => simp
  | some μ =>
    dsimp only
    have hαμ : f4AddRoot α μ = some ω := by
      rw [f4AddRoot_eq_some_iff] at hbd ⊢; rw [hω, hbd]; abel
    rw [f4StructureConstant_of_add_some s hbd, f4StructureConstant_of_add_some s hαμ]
    linear_combination
      (s.rootSign α : ℤ) * (s.rootSign β : ℤ) * (s.rootSign δ : ℤ) * (s.rootSign ω : ℤ) *
        f4PosStructureConstant β δ * f4PosStructureConstant α μ *
        ExtraspecialSigns.val_rootSign_mul_self s μ

private def esIdxForSum : Fin 24 → Fin 20 :=
  ![0, 0, 0, 0, 10, 1, 11, 2, 3, 0, 16, 12, 4, 13, 5, 6, 17, 7, 8, 14, 9, 15, 18, 19]

private def rootAbsHt (α : Fin 48) : ℕ :=
  let (w₀, w₁, w₂, w₃) := f4Root4 α
  (11 * w₀ + 21 * w₁ + 15 * w₂ + 8 * w₃).natAbs

private def triHeightSum (α β : Fin 48) : ℕ :=
  match f4AddRoot α β with
  | some γ => rootAbsHt α + rootAbsHt β + rootAbsHt γ
  | none => 0

private theorem rootAbsHt_opposite (α : Fin 48) :
    rootAbsHt (f4OppositeRootIndex α) = rootAbsHt α := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; revert α; decide

private theorem triHeightSum_comm (α β : Fin 48) : triHeightSum β α = triHeightSum α β := by
  dsimp only [triHeightSum]; rw [f4AddRoot_comm β α]
  cases f4AddRoot α β with | none => rfl | some _ => dsimp only; omega

private theorem triHeightSum_opposite (α β : Fin 48) :
    triHeightSum (f4OppositeRootIndex α) (f4OppositeRootIndex β) = triHeightSum α β := by
  dsimp only [triHeightSum]; rw [f4AddRoot_opposite]
  cases f4AddRoot α β with | none => rfl | some _ => simp only [Option.map_some, rootAbsHt_opposite]

private def carterStepValid (i j : Fin 24) : Bool :=
  let α := f4LexEquiv (Fin.castAdd 24 i)
  let β := f4LexEquiv (Fin.castAdd 24 j)
  if i < j && !decide ((i, j) ∈ f4ExtraspecialLexPairs) then
    match f4AddRoot α β with
    | none => true
    | some γ =>
      if hγ : (f4LexEquiv.symm γ).1 < 24 then
        let k := esIdxForSum ⟨(f4LexEquiv.symm γ).1, hγ⟩
        let q₁ := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1)
        let q₂ := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)
        let δ := q₁ + 24
        decide (f4AddRoot q₁ q₂ = some γ) && decide (f4AddRoot δ γ = some q₂) &&
        decide (β ≠ α + 24) && decide (δ ≠ β + 24) && decide (α ≠ δ + 24) &&
        decide (f4AddRoot γ δ = some q₂) &&
        decide (jacobiTerm f4PosSCFast α β δ + jacobiTerm f4PosSCFast β δ α +
          jacobiTerm f4PosSCFast δ α β = 0) &&
        decide (triHeightSum β δ < triHeightSum α β) &&
        (match f4AddRoot β δ with
          | some μ₁ => decide (triHeightSum α μ₁ < triHeightSum α β) | none => true) &&
        decide (triHeightSum δ α < triHeightSum α β) &&
        (match f4AddRoot δ α with
          | some μ₂ => decide (triHeightSum β μ₂ < triHeightSum α β) | none => true)
      else false
  else true

private theorem carterStepValid_eq_true (i j : Fin 24) : carterStepValid i j = true := by
  fin_cases i <;> (revert j; decide)

private theorem f4_sc_skew (x y : Fin 48) : f4TauSc y x = -f4TauSc x y :=
  structureConstant_skew (t := F4) (ht := valid_F4)
    (Fin.cast numRoots_F4.symm x) (Fin.cast numRoots_F4.symm y)

private theorem f4_pinned_cyc_eq {x y z : Fin 48} (hz : f4AddRoot x y = some z)
    (heq : f4TauSc x y = f4StructureConstant f4GraphPinnedSigns x y) :
    f4TauSc y (f4OppositeRootIndex z) =
      f4StructureConstant f4GraphPinnedSigns y (f4OppositeRootIndex z) :=
  mul_right_cancel₀ (f4Length_pos z).ne'
    ((f4_structureConstant_cyclic hz).symm.trans
      ((congr_arg (· * f4Length x) heq).trans
        (f4StructureConstant_cyclic f4GraphPinnedSigns hz)))

private theorem f4_pinned_opp_eq {x y : Fin 48}
    (heq : f4TauSc x y = f4StructureConstant f4GraphPinnedSigns x y) :
    f4TauSc (f4OppositeRootIndex x) (f4OppositeRootIndex y) =
      f4StructureConstant f4GraphPinnedSigns (f4OppositeRootIndex x) (f4OppositeRootIndex y) := by
  let x' := Fin.cast numRoots_F4.symm x
  let y' := Fin.cast numRoots_F4.symm y
  have hs := structureConstant_reflectionPerm_self_reflectionPerm_self (t := F4) (ht := valid_F4)
    (α := x') (β := y')
  have hrx : (scDatum F4 valid_F4).reflectionPerm x' x' =
      Fin.cast numRoots_F4.symm (f4OppositeRootIndex x) := by
    rw [f4_reflectionPerm_self, cast_cast_symm]
  have hry : (scDatum F4 valid_F4).reflectionPerm y' y' =
      Fin.cast numRoots_F4.symm (f4OppositeRootIndex y) := by
    rw [f4_reflectionPerm_self, cast_cast_symm]
  rw [hrx, hry] at hs
  change f4TauSc (f4OppositeRootIndex x) (f4OppositeRootIndex y) = -f4TauSc x y at hs
  rw [hs, f4StructureConstant_opposite, heq]

private theorem f4_structureConstant_eq_pinned_pos_lt {n : ℕ}
    (ih : ∀ m < n, ∀ α β : Fin 48, triHeightSum α β = m →
      f4TauSc α β = f4StructureConstant f4GraphPinnedSigns α β)
    (i j : Fin 24) (hij : i < j)
    (htri : triHeightSum (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) = n) :
    f4TauSc (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) =
      f4StructureConstant f4GraphPinnedSigns
        (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) := by
  let α := f4LexEquiv (Fin.castAdd 24 i)
  let β := f4LexEquiv (Fin.castAdd 24 j)
  by_cases hes : (i, j) ∈ f4ExtraspecialLexPairs
  · rw [← ofFn_f4ExtraspecialPairAt, List.mem_ofFn] at hes
    obtain ⟨k, hk⟩ := hes
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk.symm
    exact f4_structureConstant_eq_pinned_on_extraspecial k
  · have hvalid := carterStepValid_eq_true i j
    simp only [carterStepValid, hij, hes, decide_true, decide_false, Bool.not_false,
      Bool.and_self, ↓reduceIte] at hvalid
    cases hγ : f4AddRoot α β with
    | none =>
      have hnotmem : (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm α) +
          (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm β) ∉
          Set.range (scDatum F4 valid_F4).root :=
        mt f4_root_add_mem_range_iff.mp (by
          rw [cast_cast_symm, cast_cast_symm]; exact (f4AddRoot_eq_none_iff α β).mp hγ)
      have hzero : f4TauSc α β = 0 := structureConstant_eq_zero hnotmem
      exact hzero.trans (f4StructureConstant_eq_zero_of_add_none f4GraphPinnedSigns α β hγ).symm
    | some γ =>
      rw [hγ] at hvalid
      dsimp only at hvalid
      by_cases hγlt : (f4LexEquiv.symm γ).1 < 24
      swap
      · simp only [hγlt, ↓reduceDIte, Bool.false_eq_true] at hvalid
      simp only [hγlt, ↓reduceDIte, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hvalid
      rcases hvalid with ⟨hq₁₂, hδγ, hab_opp, hbd_opp, hda_opp, hγδ,
        hjac_pos, hlt_bd, hlt_aμ₁, hlt_da, hlt_bμ₂⟩
      let k := esIdxForSum ⟨(f4LexEquiv.symm γ).1, hγlt⟩
      let q₁ := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1)
      let q₂ := f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)
      let δ := q₁ + 24
      have hδ_eq : δ = f4OppositeRootIndex q₁ := (f4OppositeRootIndex_eq_add_twentyFour q₁).symm
      rw [← f4OppositeRootIndex_eq_add_twentyFour α] at hab_opp
      rw [← f4OppositeRootIndex_eq_add_twentyFour β] at hbd_opp
      rw [← f4OppositeRootIndex_eq_add_twentyFour (q₁ + 24)] at hda_opp
      have hjac_pos' : jacobiTerm f4PosStructureConstant α β δ +
          jacobiTerm f4PosStructureConstant β δ α +
          jacobiTerm f4PosStructureConstant δ α β = 0 := by
        simpa only [jacobiTerm, f4PosSCFast_eq] using hjac_pos
      have hjac₁ := f4_structureConstant_jacobi hab_opp hbd_opp hda_opp hγ hγδ
      have hsum_q₂ : f4Root q₂ = f4Root α + f4Root β + f4Root δ := by
        rw [(f4AddRoot_eq_some_iff γ δ q₂).mp hγδ, (f4AddRoot_eq_some_iff α β γ).mp hγ]
      have hjac₂ : jacobiTerm (f4StructureConstant f4GraphPinnedSigns) α β δ +
          jacobiTerm (f4StructureConstant f4GraphPinnedSigns) β δ α +
          jacobiTerm (f4StructureConstant f4GraphPinnedSigns) δ α β = 0 := by
        rw [jacobiTerm_f4StructureConstant f4GraphPinnedSigns hsum_q₂,
          jacobiTerm_f4StructureConstant f4GraphPinnedSigns (by rw [hsum_q₂]; abel),
          jacobiTerm_f4StructureConstant f4GraphPinnedSigns (by rw [hsum_q₂]; abel)]
        linear_combination
          (f4GraphPinnedSigns.rootSign α : ℤ) * (f4GraphPinnedSigns.rootSign β : ℤ) *
            (f4GraphPinnedSigns.rootSign δ : ℤ) * (f4GraphPinnedSigns.rootSign q₂ : ℤ) * hjac_pos'
      have hδγ_eq : f4TauSc δ γ = f4StructureConstant f4GraphPinnedSigns δ γ := by
        have hq_skew : f4TauSc q₂ q₁ = f4StructureConstant f4GraphPinnedSigns q₂ q₁ := by
          rw [f4_sc_skew, f4StructureConstant_skew, f4_structureConstant_eq_pinned_on_extraspecial]
        have hq_opp := f4_pinned_opp_eq (f4_pinned_cyc_eq ((f4AddRoot_comm q₂ q₁).trans hq₁₂)
          hq_skew)
        rwa [f4OppositeRootIndex_f4OppositeRootIndex, ← hδ_eq] at hq_opp
      have hδγ_ne : f4StructureConstant f4GraphPinnedSigns δ γ ≠ 0 := fun h0 ↦ by
        have habs := abs_f4StructureConstant_of_add_some f4GraphPinnedSigns hδγ
        rw [h0, abs_zero] at habs; omega
      have hterm1 : jacobiTerm f4TauSc α β δ =
          jacobiTerm (f4StructureConstant f4GraphPinnedSigns) α β δ := by
        dsimp only [jacobiTerm]
        cases hbd : f4AddRoot β δ with
        | none => rfl
        | some μ₁ =>
          dsimp only
          rw [hbd, decide_eq_true_eq] at hlt_aμ₁
          rw [ih _ (htri ▸ hlt_bd) β δ rfl, ih _ (htri ▸ hlt_aμ₁) α μ₁ rfl]
      have hterm2 : jacobiTerm f4TauSc β δ α =
          jacobiTerm (f4StructureConstant f4GraphPinnedSigns) β δ α := by
        dsimp only [jacobiTerm]
        cases hda : f4AddRoot δ α with
        | none => rfl
        | some μ₂ =>
          dsimp only
          rw [hda, decide_eq_true_eq] at hlt_bμ₂
          rw [ih _ (htri ▸ hlt_da) δ α rfl, ih _ (htri ▸ hlt_bμ₂) β μ₂ rfl]
      have hterm3₁ : jacobiTerm f4TauSc δ α β =
          f4TauSc α β * f4StructureConstant f4GraphPinnedSigns δ γ := by
        simp [jacobiTerm, hγ, hδγ_eq]
      have hterm3₂ : jacobiTerm (f4StructureConstant f4GraphPinnedSigns) δ α β =
          f4StructureConstant f4GraphPinnedSigns α β *
            f4StructureConstant f4GraphPinnedSigns δ γ := by simp [jacobiTerm, hγ]
      rw [hterm1, hterm2, hterm3₁] at hjac₁; rw [hterm3₂] at hjac₂
      exact mul_right_cancel₀ hδγ_ne (by linarith)

private theorem f4_structureConstant_eq_pinned_of_triHeightSum (n : ℕ) :
    ∀ α β : Fin 48, triHeightSum α β = n →
      f4TauSc α β = f4StructureConstant f4GraphPinnedSigns α β := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hpos_pos : ∀ x y : Fin 48, x.1 < 24 → y.1 < 24 → triHeightSum x y = n →
        f4TauSc x y = f4StructureConstant f4GraphPinnedSigns x y := by
      intro x y hx hy htri
      let i : Fin 24 := table1ToTauCetiPos.symm ⟨x.1, hx⟩
      let j : Fin 24 := table1ToTauCetiPos.symm ⟨y.1, hy⟩
      have hxi : f4LexEquiv (Fin.castAdd 24 i) = x := by
        rw [f4LexEquiv_castAdd, Equiv.apply_symm_apply]; rfl
      have hyj : f4LexEquiv (Fin.castAdd 24 j) = y := by
        rw [f4LexEquiv_castAdd, Equiv.apply_symm_apply]; rfl
      rw [← hxi, ← hyj] at htri ⊢
      rcases lt_trichotomy i j with hij | heq | hji
      · exact f4_structureConstant_eq_pinned_pos_lt ih i j hij htri
      · rw [heq]
        have h1 := f4_sc_skew (f4LexEquiv (Fin.castAdd 24 j)) (f4LexEquiv (Fin.castAdd 24 j))
        have h2 := f4StructureConstant_skew f4GraphPinnedSigns
          (f4LexEquiv (Fin.castAdd 24 j)) (f4LexEquiv (Fin.castAdd 24 j))
        omega
      · rw [f4_sc_skew, f4StructureConstant_skew,
          f4_structureConstant_eq_pinned_pos_lt ih j i hji ((triHeightSum_comm _ _).trans htri)]
    have hpos_neg : ∀ x y z : Fin 48, x.1 < 24 → 24 ≤ y.1 → f4AddRoot x y = some z →
        triHeightSum x y = n → f4TauSc x y = f4StructureConstant f4GraphPinnedSigns x y := by
      intro x y z hx hy hz htri
      by_cases hzlt : z.1 < 24
      · have hyopp := (f4OppositeRootIndex_lt_twentyFour_iff y).mpr hy
        have hadd' : f4AddRoot z (f4OppositeRootIndex y) = some x := by
          rw [f4AddRoot_eq_some_iff] at hz ⊢; rw [f4Root_opposite, hz]; abel
        have htri' : triHeightSum z (f4OppositeRootIndex y) = n := by
          simp only [triHeightSum, hz, hadd'] at htri ⊢; rw [rootAbsHt_opposite y]; omega
        have heq2 := f4_pinned_opp_eq (f4_pinned_cyc_eq hadd'
          (hpos_pos z (f4OppositeRootIndex y) hzlt hyopp htri'))
        rw [f4OppositeRootIndex_f4OppositeRootIndex, f4OppositeRootIndex_f4OppositeRootIndex]
          at heq2
        rw [f4_sc_skew, f4StructureConstant_skew, heq2]
      · have hzopp := (f4OppositeRootIndex_lt_twentyFour_iff z).mpr (Nat.le_of_not_lt hzlt)
        have hadd' : f4AddRoot (f4OppositeRootIndex z) x = some (f4OppositeRootIndex y) := by
          rw [f4AddRoot_eq_some_iff] at hz ⊢; rw [f4Root_opposite, f4Root_opposite, hz]; abel
        have htri' : triHeightSum (f4OppositeRootIndex z) x = n := by
          simp only [triHeightSum, hz, hadd'] at htri ⊢
          rw [rootAbsHt_opposite z, rootAbsHt_opposite y]; omega
        have heq1 := f4_pinned_cyc_eq hadd' (hpos_pos (f4OppositeRootIndex z) x hzopp hx htri')
        rwa [f4OppositeRootIndex_f4OppositeRootIndex] at heq1
    intro α β htri
    cases hγ : f4AddRoot α β with
    | none =>
      have hnotmem : (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm α) +
          (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm β) ∉
          Set.range (scDatum F4 valid_F4).root :=
        mt f4_root_add_mem_range_iff.mp (by
          rw [cast_cast_symm, cast_cast_symm]; exact (f4AddRoot_eq_none_iff α β).mp hγ)
      have hzero : f4TauSc α β = 0 := structureConstant_eq_zero hnotmem
      exact hzero.trans (f4StructureConstant_eq_zero_of_add_none f4GraphPinnedSigns α β hγ).symm
    | some γ =>
      by_cases hα : α.1 < 24 <;> by_cases hβ : β.1 < 24
      · exact hpos_pos α β hα hβ htri
      · exact hpos_neg α β γ hα (Nat.le_of_not_lt hβ) hγ htri
      · rw [f4_sc_skew, f4StructureConstant_skew,
          hpos_neg β α γ hβ (Nat.le_of_not_lt hα) ((f4AddRoot_comm β α).trans hγ)
            ((triHeightSum_comm α β).trans htri)]
      · have hαopp := (f4OppositeRootIndex_lt_twentyFour_iff α).mpr (Nat.le_of_not_lt hα)
        have hβopp := (f4OppositeRootIndex_lt_twentyFour_iff β).mpr (Nat.le_of_not_lt hβ)
        have heq := f4_pinned_opp_eq (hpos_pos (f4OppositeRootIndex α) (f4OppositeRootIndex β)
          hαopp hβopp ((triHeightSum_opposite α β).trans htri))
        rwa [f4OppositeRootIndex_f4OppositeRootIndex, f4OppositeRootIndex_f4OppositeRootIndex]
          at heq

private theorem f4_structureConstant_eq_pinned (α β : Fin 48) :
    f4TauSc α β = f4StructureConstant f4GraphPinnedSigns α β :=
  f4_structureConstant_eq_pinned_of_triHeightSum (triHeightSum α β) α β rfl

/-- The Chevalley sign choice on `DynkinType.F4` realizing the all-positive extraspecial
structure-constant table `f4PosStructureConstant` on all $48 \times 48$ root pairs. -/
noncomputable def f4GraphAllPosSignChoice : ChevalleySignChoice F4 valid_F4 where
  sign α := f4GraphPinnedSigns.rootSign (Fin.cast numRoots_F4 α)
  sign_opposite α := by
    rw [f4_reflectionPerm_self α, cast_cast_symm]
    exact f4GraphPinnedSigns.rootSign_opposite (Fin.cast numRoots_F4 α)

/-- Evaluating `signedStructureConstant f4GraphAllPosSignChoice` on any pair `(α, β)` of roots of
`DynkinType.F4` yields the all-positive structure constant `f4PosStructureConstant` along
`Fin.cast numRoots_F4`. -/
@[simp, grind =]
theorem signedStructureConstant_f4GraphAllPosSignChoice (α β : Fin F4.numRoots) :
    signedStructureConstant f4GraphAllPosSignChoice α β =
      f4PosStructureConstant (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β) := by
  rw [signedStructureConstant_def f4GraphAllPosSignChoice α β, rootAdd_F4_eq_f4AddRoot]
  cases h : f4AddRoot (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β) with
  | none =>
    simp only [Option.map_none]
    exact (f4PosStructureConstant_eq_zero_of_add_none _ _ h).symm
  | some γ =>
    simp only [Option.map_some]
    dsimp only [f4GraphAllPosSignChoice]
    have htau : F4.structureConstant valid_F4 α β =
        f4TauSc (Fin.cast numRoots_F4 α) (Fin.cast numRoots_F4 β) := by
      dsimp only [f4TauSc]; rw [cast_symm_cast, cast_symm_cast]
    rw [cast_cast_symm, htau, f4_structureConstant_eq_pinned, ← f4StructureConstant_mul _ _ h,
      ExtraspecialSigns.mul_self, f4StructureConstant_allOnes]

/-! ### 2. Table 1 Positive/Negative Root Equivalences and Simple-Root Subsets -/

private theorem f4LexEquiv_castAdd_mem_posRoots (i : Fin 24) :
    Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 i)) ∈
      posRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) := by
  rw [mem_posRoots_F4_iff, Fin.val_cast, f4LexEquiv_castAdd]
  exact (table1ToTauCetiPos i).isLt

private theorem f4LexEquiv_addNat_mem_negRoots (i : Fin 24) :
    Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.addNat i 24)) ∈
      negRoots (scDatum F4 valid_F4) (scBase F4 valid_F4) := by
  rw [mem_negRoots_F4_iff, Fin.val_cast, f4LexEquiv_addNat, Fin.val_addNat]; omega

/-- Equivalence between 0-indexed Table 1 positive root numbers `i : Fin 24` (representing root
`i + 1` in Table 1) and `posRootsSubtype DynkinType.F4 DynkinType.valid_F4`. -/
def f4Table1PosSubtypeEquiv : Fin 24 ≃ posRootsSubtype F4 valid_F4 where
  toFun i := ⟨Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 i)),
    f4LexEquiv_castAdd_mem_posRoots i⟩
  invFun r := table1ToTauCetiPos.symm ⟨r.1.1, (mem_posRoots_F4_iff r.1).mp r.2⟩
  left_inv i := by simp [f4LexEquiv_castAdd]
  right_inv r := by
    apply Subtype.ext
    ext
    dsimp
    rw [f4LexEquiv_castAdd, Equiv.apply_symm_apply]
    rfl

/-- Underlying root index of `f4Table1PosSubtypeEquiv i`. -/
@[simp, grind =]
theorem f4Table1PosSubtypeEquiv_coe (i : Fin 24) :
    (f4Table1PosSubtypeEquiv i).1 =
      Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 i)) := by rfl

/-- Equivalence between 0-indexed Table 1 negative root numbers `i : Fin 24` (representing negative
root `-(i + 1)`) and `negRootsSubtype DynkinType.F4 DynkinType.valid_F4`. -/
def f4Table1NegSubtypeEquiv : Fin 24 ≃ negRootsSubtype F4 valid_F4 where
  toFun i := ⟨Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.addNat i 24)),
    f4LexEquiv_addNat_mem_negRoots i⟩
  invFun r :=
    have hr : 24 ≤ r.1.1 := (mem_negRoots_F4_iff r.1).mp r.2
    have hlt : r.1.1 < 48 := numRoots_F4 ▸ r.1.isLt
    table1ToTauCetiPos.symm ⟨r.1.1 - 24, by omega⟩
  left_inv i := by simp [f4LexEquiv_addNat]
  right_inv r := by
    apply Subtype.ext
    have hr : 24 ≤ r.1.1 := (mem_negRoots_F4_iff r.1).mp r.2
    have hlt : r.1.1 < 48 := numRoots_F4 ▸ r.1.isLt
    ext
    dsimp
    rw [f4LexEquiv_addNat, Equiv.apply_symm_apply]
    simp; omega

/-- Underlying root index of `f4Table1NegSubtypeEquiv i`. -/
@[simp, grind =]
theorem f4Table1NegSubtypeEquiv_coe (i : Fin 24) :
    (f4Table1NegSubtypeEquiv i).1 =
      Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.addNat i 24)) := by rfl

/-- `posToNegSubtype` intertwines `f4Table1PosSubtypeEquiv` with `f4Table1NegSubtypeEquiv`. -/
@[simp, grind =]
theorem posToNegSubtype_f4Table1PosSubtypeEquiv (i : Fin 24) :
    posToNegSubtype F4 valid_F4 (f4Table1PosSubtypeEquiv i) = f4Table1NegSubtypeEquiv i := by
  apply Subtype.ext
  rw [posToNegSubtype_coe, f4Table1PosSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe,
    f4_reflectionPerm_self, cast_cast_symm, f4OppositeRootIndex_f4LexEquiv_castAdd]

/-- The full fundamental system $\Delta = \{a, b, c, d\}$ of `DynkinType.F4` (`{0, 1, 2, 3}`,
where `0 = a`, `1 = b`, `2 = c`, `3 = d`). -/
def f4DeltaAll : Finset (Fin F4.numRoots) :=
  {Fin.cast numRoots_F4.symm (Fin.castAdd 44 0),
   Fin.cast numRoots_F4.symm (Fin.castAdd 44 1),
   Fin.cast numRoots_F4.symm (Fin.castAdd 44 2),
   Fin.cast numRoots_F4.symm (Fin.castAdd 44 3)}

/-- Unfolding identity for `f4DeltaAll`. -/
theorem f4DeltaAll_def :
    f4DeltaAll =
      {Fin.cast numRoots_F4.symm (Fin.castAdd 44 0),
       Fin.cast numRoots_F4.symm (Fin.castAdd 44 1),
       Fin.cast numRoots_F4.symm (Fin.castAdd 44 2),
       Fin.cast numRoots_F4.symm (Fin.castAdd 44 3)} := by rfl

/-- The three-element simple-root subset $\Delta = \{b, c, d\}$ (removing $a$ from `f4DeltaAll`). -/
def f4DeltaBCD : Finset (Fin F4.numRoots) :=
  {Fin.cast numRoots_F4.symm (Fin.castAdd 44 1),
   Fin.cast numRoots_F4.symm (Fin.castAdd 44 2),
   Fin.cast numRoots_F4.symm (Fin.castAdd 44 3)}

/-- Unfolding identity for `f4DeltaBCD`. -/
theorem f4DeltaBCD_def :
    f4DeltaBCD =
      {Fin.cast numRoots_F4.symm (Fin.castAdd 44 1),
       Fin.cast numRoots_F4.symm (Fin.castAdd 44 2),
       Fin.cast numRoots_F4.symm (Fin.castAdd 44 3)} := by rfl

/-- `f4DeltaAll` equals the full simple-root support `(F4.simplyConnectedBase valid_F4).support`. -/
theorem f4DeltaAll_eq_support : f4DeltaAll = (scBase F4 valid_F4).support := by
  have hmem (k : Fin 48) : k ∈ ({0, 1, 2, 3} : Finset (Fin 48)) ↔ k.1 < 4 := by
    revert k; decide
  ext k
  have hk : k ∈ f4DeltaAll ↔ Fin.cast numRoots_F4 k ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaAll, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  rw [hk, hmem, mem_support_simplyConnectedBase F4 valid_F4]
  rfl

/-- `f4DeltaAll` is contained in `(F4.simplyConnectedBase valid_F4).support`. -/
theorem f4DeltaAll_subset_support : f4DeltaAll ⊆ (scBase F4 valid_F4).support :=
  f4DeltaAll_eq_support.le

/-- `f4DeltaBCD` is obtained from `f4DeltaAll` by erasing simple root $a$. -/
theorem f4DeltaBCD_eq_erase_a :
    f4DeltaBCD = f4DeltaAll.erase (Fin.cast numRoots_F4.symm (Fin.castAdd 44 0)) := by
  have h1 : ∀ k : Fin 48, k ∈ ({1, 2, 3} : Finset (Fin 48)) ↔
      k ∈ ({0, 1, 2, 3} : Finset (Fin 48)).erase 0 := by decide
  ext k
  have hL : k ∈ f4DeltaBCD ↔ Fin.cast numRoots_F4 k ∈ ({1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaBCD, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  have hR : k ∈ f4DeltaAll.erase (Fin.cast numRoots_F4.symm (Fin.castAdd 44 0)) ↔
      Fin.cast numRoots_F4 k ∈ ({0, 1, 2, 3} : Finset (Fin 48)).erase 0 := by
    simp only [f4DeltaAll, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_cast]
    rfl
  rw [hL, hR]
  exact h1 (Fin.cast numRoots_F4 k)

/-- `f4DeltaBCD` is contained in `(F4.simplyConnectedBase valid_F4).support`. -/
theorem f4DeltaBCD_subset_support : f4DeltaBCD ⊆ (scBase F4 valid_F4).support := by
  rw [← f4DeltaAll_eq_support, f4DeltaBCD_eq_erase_a]; exact Finset.erase_subset _ _

/-- Expresses `f4DeltaAll` in terms of Table 1 indices `9` ($a$), `3` ($b$), `1` ($c$),
`0` ($d$). -/
theorem f4DeltaAll_eq_table1 :
    f4DeltaAll =
      {Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 9)),
       Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 3)),
       Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 1)),
       Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 0))} := by
  have h1 : ({0, 1, 2, 3} : Finset (Fin 48)) =
      {f4LexEquiv (Fin.castAdd 24 9), f4LexEquiv (Fin.castAdd 24 3),
        f4LexEquiv (Fin.castAdd 24 1), f4LexEquiv (Fin.castAdd 24 0)} := by decide
  ext k
  have hL : k ∈ f4DeltaAll ↔ Fin.cast numRoots_F4 k ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaAll, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  have hR : k ∈ ({Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 9)),
        Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 3)),
        Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 1)),
        Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 0))} : Finset (Fin F4.numRoots)) ↔
      Fin.cast numRoots_F4 k ∈ ({f4LexEquiv (Fin.castAdd 24 9), f4LexEquiv (Fin.castAdd 24 3),
        f4LexEquiv (Fin.castAdd 24 1), f4LexEquiv (Fin.castAdd 24 0)} : Finset (Fin 48)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
  rw [hL, hR]
  exact Finset.ext_iff.mp h1 (Fin.cast numRoots_F4 k)

/-- Expresses `f4DeltaBCD` in terms of Table 1 indices `3` ($b$), `1` ($c$), and `0` ($d$). -/
theorem f4DeltaBCD_eq_table1 :
    f4DeltaBCD =
      {Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 3)),
       Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 1)),
       Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 0))} := by
  have h1 : ({1, 2, 3} : Finset (Fin 48)) =
      {f4LexEquiv (Fin.castAdd 24 3), f4LexEquiv (Fin.castAdd 24 1),
        f4LexEquiv (Fin.castAdd 24 0)} := by decide
  ext k
  have hL : k ∈ f4DeltaBCD ↔ Fin.cast numRoots_F4 k ∈ ({1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaBCD, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  have hR : k ∈ ({Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 3)),
        Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 1)),
        Fin.cast numRoots_F4.symm (f4LexEquiv (Fin.castAdd 24 0))} : Finset (Fin F4.numRoots)) ↔
      Fin.cast numRoots_F4 k ∈ ({f4LexEquiv (Fin.castAdd 24 3), f4LexEquiv (Fin.castAdd 24 1),
        f4LexEquiv (Fin.castAdd 24 0)} : Finset (Fin 48)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
  rw [hL, hR]
  exact Finset.ext_iff.mp h1 (Fin.cast numRoots_F4 k)

/-- Height of the `i`-th positive Table 1 root equals `table1Height i`. -/
theorem f4_height_table1Pos (i : Fin 24) :
    (scBase F4 valid_F4).height (f4Table1PosSubtypeEquiv i).1 = (table1Height i : ℤ) := by
  rw [f4Table1PosSubtypeEquiv_coe, f4_height_eq, cast_cast_symm,
    f4SimplyConnectedBase_height_eq_sum, f4LexEquiv_castAdd, table1Height_eq_sum, Nat.cast_sum]
  simp only [f4SimpleCoeff_table1ToTauCetiPos]

private theorem f4_height_table1Neg (i : Fin 24) :
    (scBase F4 valid_F4).height (f4Table1NegSubtypeEquiv i).1 = -(table1Height i : ℤ) := by
  rw [← posToNegSubtype_f4Table1PosSubtypeEquiv, posToNegSubtype_coe,
    height_reflectionPerm_self_eq_neg, f4_height_table1Pos]

/-- Height difference between any two negative roots of `DynkinType.F4` is at most `10`. -/
theorem f4_height_diff_neg_le_ten (s r : negRootsSubtype F4 valid_F4) :
    (scBase F4 valid_F4).height r.1 - (scBase F4 valid_F4).height s.1 ≤ 10 := by
  obtain ⟨i, rfl⟩ := f4Table1NegSubtypeEquiv.surjective s
  obtain ⟨j, rfl⟩ := f4Table1NegSubtypeEquiv.surjective r
  rw [f4_height_table1Neg, f4_height_table1Neg]
  have h1 : ∀ k : Fin 24, 1 ≤ table1Height k ∧ table1Height k ≤ 11 := fun k ↦ by
    rw [table1Height_def]; revert k; decide
  have := h1 i; have := h1 j; omega

/-- Characterization of `NegRootEdge F4 valid_F4 Δ s r` as existence of `q ∈ Δ` with
`root r = root s + root q`. -/
theorem negRootEdge_f4_iff {Δ : Finset (Fin F4.numRoots)}
    (hΔ : Δ ⊆ (scBase F4 valid_F4).support) (s r : negRootsSubtype F4 valid_F4) :
    NegRootEdge F4 valid_F4 Δ s r ↔
      ∃ q ∈ Δ, (scDatum F4 valid_F4).root r.1 =
        (scDatum F4 valid_F4).root s.1 + (scDatum F4 valid_F4).root q := by
  constructor
  · intro hedge
    have hM1 : (negAdjMatrix F4 valid_F4 Δ ^ 1) s r = 1 := by classical simp [hedge]
    have hnonneg : ∀ k (x y : negRootsSubtype F4 valid_F4),
        0 ≤ (negAdjMatrix F4 valid_F4 Δ ^ k) x y := by
      classical
      intro k; induction k with
      | zero => intro x y; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> omega
      | succ m ih =>
        intro x y; rw [pow_succ', Matrix.mul_apply]
        refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ?_ (ih z y)
        rw [negAdjMatrix_apply]; split_ifs <;> omega
    have hd1 : (scBase F4 valid_F4).height r.1 - (scBase F4 valid_F4).height s.1 ≤ 1 := by
      by_contra hgt
      have hd10 := f4_height_diff_neg_le_ten s r
      let k₀ := ((scBase F4 valid_F4).height r.1 - (scBase F4 valid_F4).height s.1).toNat
      have hk₀_eq : ((scBase F4 valid_F4).height r.1 - (scBase F4 valid_F4).height s.1).toNat =
          k₀ := rfl
      have hk₀ : k₀ ∈ Finset.Icc 2 10 := by rw [Finset.mem_Icc]; omega
      have hne : r ≠ s := by rintro rfl; omega
      have hpow := card_properRootDecompositions_neg_eq_pow_negAdjMatrix hΔ hne (by omega)
      have hsum := card_properRootDecompositions_neg_eq_sum_pow hΔ 10 s r hd10
      have hsplit : Finset.Icc 1 10 = insert 1 (Finset.Icc 2 10) := by decide
      rw [hk₀_eq] at hpow
      rw [hpow, hsplit, Finset.sum_insert (by decide), hM1, ← Finset.add_sum_erase _ _ hk₀] at hsum
      have hrest : 0 ≤ ∑ x ∈ (Finset.Icc 2 10).erase k₀, (negAdjMatrix F4 valid_F4 Δ ^ x) s r :=
        Finset.sum_nonneg fun x _ ↦ hnonneg x s r
      have hk₀_nn : 0 ≤ (negAdjMatrix F4 valid_F4 Δ ^ k₀) s r := hnonneg k₀ s r
      omega
    have hcard := card_properRootDecompositions_neg_eq_sum_pow hΔ 1 s r hd1
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton, hM1] at hcard
    have hpos : 0 < (properRootDecompositions F4 valid_F4 Δ r.1 s.1).card := by omega
    obtain ⟨qs, hqs⟩ := Finset.card_pos.mp hpos
    rw [properRootDecompositions_def, Finset.mem_filter, mem_rootDecompositions_iff hΔ] at hqs
    obtain ⟨hdecomp, hne_nil⟩ := hqs
    rcases qs with _ | ⟨q, _ | ⟨q', qs'⟩⟩
    · exact absurd rfl hne_nil
    · obtain ⟨hq, s₁, hs₁, hnil⟩ := isRootDecomposition_cons_iff.mp hdecomp
      have hr1 : r.1 = s₁ := isRootDecomposition_nil_iff.mp hnil
      exact ⟨q, hq, by rw [hr1, hs₁]⟩
    · have hht := hdecomp.height_eq hΔ
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hht
      omega
  · rintro ⟨q, hq, hr⟩
    by_contra hnot
    have h1 := negWeightMatrix_apply_of_root_eq_add (1 : ChevalleySignChoice F4 valid_F4) hq hr
    rw [negWeightMatrix_apply_eq_zero (1 : ChevalleySignChoice F4 valid_F4) hnot,
      signedStructureConstant_one] at h1
    exact structureConstant_ne_zero ⟨r.1, hr⟩ h1.symm

/-! ### 3. Picture 7: Directed Weighted Graph $G(F_4^-, \{a, b, c, d\})$ -/

/-- The 34 directed weighted edges `(s, r, q, w)` drawn in Picture 7 (`main.tex` lines 5638–5734),
where `s, r : Fin 24` denote negative vertices `-(s + 1)` and `-(r + 1)`, `q : Fin 4` denotes the
fundamental root label (`0 = a`, `1 = b`, `2 = c`, `3 = d`), and `w : ℤ` is the printed edge
weight. -/
def f4Picture7Edges : List (Fin 24 × Fin 24 × Fin 4 × ℤ) :=
  [(2, 0, 2, -1), (2, 1, 3, 1), (4, 1, 1, -1), (4, 3, 2, 2), (5, 2, 1, -1),
   (5, 4, 3, 1), (6, 4, 2, 1), (7, 5, 2, 1), (7, 6, 3, 2), (8, 7, 3, 1),
   (10, 3, 0, -1), (10, 9, 1, 1), (11, 4, 0, -1), (11, 10, 2, 2), (12, 5, 0, -1),
   (12, 11, 3, 1), (13, 6, 0, -1), (13, 11, 2, 1), (14, 7, 0, -1), (14, 12, 2, 1),
   (14, 13, 3, 2), (15, 8, 0, -1), (15, 14, 3, 1), (16, 13, 1, 1), (17, 14, 1, 1),
   (17, 16, 3, 2), (18, 15, 1, 1), (18, 17, 3, 1), (19, 17, 2, 1), (20, 18, 2, 2),
   (20, 19, 3, 1), (21, 20, 2, 1), (22, 21, 1, 1), (23, 22, 0, 1)]

/-- Unfolding identity for `f4Picture7Edges`. -/
theorem f4Picture7Edges_def :
    f4Picture7Edges =
      [(2, 0, 2, -1), (2, 1, 3, 1), (4, 1, 1, -1), (4, 3, 2, 2), (5, 2, 1, -1),
       (5, 4, 3, 1), (6, 4, 2, 1), (7, 5, 2, 1), (7, 6, 3, 2), (8, 7, 3, 1),
       (10, 3, 0, -1), (10, 9, 1, 1), (11, 4, 0, -1), (11, 10, 2, 2), (12, 5, 0, -1),
       (12, 11, 3, 1), (13, 6, 0, -1), (13, 11, 2, 1), (14, 7, 0, -1), (14, 12, 2, 1),
       (14, 13, 3, 2), (15, 8, 0, -1), (15, 14, 3, 1), (16, 13, 1, 1), (17, 14, 1, 1),
       (17, 16, 3, 2), (18, 15, 1, 1), (18, 17, 3, 1), (19, 17, 2, 1), (20, 18, 2, 2),
       (20, 19, 3, 1), (21, 20, 2, 1), (22, 21, 1, 1), (23, 22, 0, 1)] := by rfl

/-- Picture 7 has exactly 34 directed weighted edges. -/
@[simp] theorem f4Picture7Edges_length : f4Picture7Edges.length = 34 := by decide

/-- All 34 edge tuples in `f4Picture7Edges` are distinct. -/
theorem f4Picture7Edges_nodup : f4Picture7Edges.Nodup := by decide

private theorem mem_f4Picture7Edges_computable_iff (s r : Fin 24) (q : Fin 4) (w : ℤ) :
    (s, r, q, w) ∈ f4Picture7Edges ↔
      f4AddRoot (f4LexEquiv (Fin.addNat s 24)) (Fin.castAdd 44 q) =
          some (f4LexEquiv (Fin.addNat r 24)) ∧
        w = f4PosStructureConstant (f4LexEquiv (Fin.addNat s 24)) (Fin.castAdd 44 q) := by
  constructor
  · intro h
    have hcheck : ∀ e ∈ f4Picture7Edges,
        f4AddRoot (f4LexEquiv (Fin.addNat e.1 24)) (Fin.castAdd 44 e.2.2.1) =
            some (f4LexEquiv (Fin.addNat e.2.1 24)) ∧
          e.2.2.2 = f4PosSCFast (f4LexEquiv (Fin.addNat e.1 24)) (Fin.castAdd 44 e.2.2.1) := by
      decide
    simpa only [f4PosSCFast_eq] using hcheck (s, r, q, w) h
  · rintro ⟨hadd, rfl⟩
    have hmem : ∀ i j : Fin 24, ∀ m : Fin 4,
        f4AddRoot (f4LexEquiv (Fin.addNat i 24)) (Fin.castAdd 44 m) =
            some (f4LexEquiv (Fin.addNat j 24)) →
          (i, j, m, f4PosSCFast (f4LexEquiv (Fin.addNat i 24)) (Fin.castAdd 44 m)) ∈
            f4Picture7Edges := by
      intro i j m; fin_cases i <;> (revert j m; decide)
    rw [← f4PosSCFast_eq]; exact hmem s r q hadd

private theorem mem_f4DeltaAll_iff_exists_fin4 (x : Fin F4.numRoots) :
    x ∈ f4DeltaAll ↔ ∃ q : Fin 4, x = Fin.cast numRoots_F4.symm (Fin.castAdd 44 q) := by
  have h1 : ∀ y : Fin 48, y ∈ ({0, 1, 2, 3} : Finset (Fin 48)) ↔
      ∃ q : Fin 4, y = Fin.castAdd 44 q := by decide
  have hx : x ∈ f4DeltaAll ↔ Fin.cast numRoots_F4 x ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaAll, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  rw [hx, h1]
  exact exists_congr fun q ↦ by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.val_cast, Fin.val_castAdd]

private theorem mem_f4DeltaBCD_iff_exists_fin4_ne_zero (x : Fin F4.numRoots) :
    x ∈ f4DeltaBCD ↔ ∃ q : Fin 4, q ≠ 0 ∧ x = Fin.cast numRoots_F4.symm (Fin.castAdd 44 q) := by
  have h1 : ∀ y : Fin 48, y ∈ ({1, 2, 3} : Finset (Fin 48)) ↔
      ∃ q : Fin 4, q ≠ 0 ∧ y = Fin.castAdd 44 q := by decide
  have hx : x ∈ f4DeltaBCD ↔ Fin.cast numRoots_F4 x ∈ ({1, 2, 3} : Finset (Fin 48)) := by
    simp only [f4DeltaBCD, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    rfl
  rw [hx, h1]
  exact exists_congr fun q ↦ and_congr_right fun _ ↦ by
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only [Fin.val_cast, Fin.val_castAdd]

/-- Exact characterization of the 34 labeled arrows of Picture 7: `(s, r, q, w) ∈ f4Picture7Edges`
holds if and only if negative root `-(r + 1)` equals `-(s + 1)` plus fundamental root `q` (`0 = a`,
`1 = b`, `2 = c`, `3 = d`) and `w` equals the `(s, r)` entry of `negWeightMatrix` for
`f4GraphAllPosSignChoice` and `f4DeltaAll`. -/
theorem mem_f4Picture7Edges_iff (s r : Fin 24) (q : Fin 4) (w : ℤ) :
    (s, r, q, w) ∈ f4Picture7Edges ↔
      (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv r).1 =
          (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv s).1 +
            (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm (Fin.castAdd 44 q)) ∧
        w = negWeightMatrix F4 valid_F4 f4GraphAllPosSignChoice f4DeltaAll
          (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r) := by
  rw [mem_f4Picture7Edges_computable_iff, f4AddRoot_eq_some_iff]
  have heq : (f4Root (f4LexEquiv (Fin.addNat r 24)) =
        f4Root (f4LexEquiv (Fin.addNat s 24)) + f4Root (Fin.castAdd 44 q)) ↔
      (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv r).1 =
        (scDatum F4 valid_F4).root (f4Table1NegSubtypeEquiv s).1 +
          (scDatum F4 valid_F4).root (Fin.cast numRoots_F4.symm (Fin.castAdd 44 q)) := by
    rw [f4_root_eq_add_iff, f4Table1NegSubtypeEquiv_coe, f4Table1NegSubtypeEquiv_coe,
      cast_cast_symm, cast_cast_symm, cast_cast_symm]
  rw [heq]
  refine and_congr_right fun hr ↦ ?_
  have hq : Fin.cast numRoots_F4.symm (Fin.castAdd 44 q) ∈ f4DeltaAll :=
    (mem_f4DeltaAll_iff_exists_fin4 _).mpr ⟨q, rfl⟩
  rw [negWeightMatrix_apply_of_root_eq_add f4GraphAllPosSignChoice hq hr,
    signedStructureConstant_f4GraphAllPosSignChoice, f4Table1NegSubtypeEquiv_coe,
    cast_cast_symm, cast_cast_symm]

/-- Adjacency in $G(F_4^-, \{a, b, c, d\})$ along `f4Table1NegSubtypeEquiv` holds if and only if
`(s, r)` appears as a directed weighted edge in `f4Picture7Edges`. -/
theorem negRootDigraph_adj_f4DeltaAll_iff (s r : Fin 24) :
    (negRootDigraph F4 valid_F4 f4DeltaAll).Adj
        (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r) ↔
      ∃ q : Fin 4, ∃ w : ℤ, (s, r, q, w) ∈ f4Picture7Edges := by
  rw [negRootDigraph_adj, negRootEdge_f4_iff f4DeltaAll_subset_support]
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨q, rfl⟩ := (mem_f4DeltaAll_iff_exists_fin4 x).mp hx
    exact ⟨q, _, (mem_f4Picture7Edges_iff s r q _).mpr ⟨hr, rfl⟩⟩
  · rintro ⟨q, w, hmem⟩
    obtain ⟨hr, _⟩ := (mem_f4Picture7Edges_iff s r q w).mp hmem
    exact ⟨Fin.cast numRoots_F4.symm (Fin.castAdd 44 q),
      (mem_f4DeltaAll_iff_exists_fin4 _).mpr ⟨q, rfl⟩, hr⟩

/-- Removing all edges marked by $a$ (`q = 0`) from `f4Picture7Edges` yields the exact adjacency
relation of $G(F_4^-, \{b, c, d\})$ (`main.tex` lines 5925–5926). -/
theorem negRootDigraph_adj_f4DeltaBCD_iff (s r : Fin 24) :
    (negRootDigraph F4 valid_F4 f4DeltaBCD).Adj
        (f4Table1NegSubtypeEquiv s) (f4Table1NegSubtypeEquiv r) ↔
      ∃ q : Fin 4, ∃ w : ℤ, q ≠ 0 ∧ (s, r, q, w) ∈ f4Picture7Edges := by
  rw [negRootDigraph_adj, negRootEdge_f4_iff f4DeltaBCD_subset_support]
  constructor
  · rintro ⟨x, hx, hr⟩
    obtain ⟨q, hq0, rfl⟩ := (mem_f4DeltaBCD_iff_exists_fin4_ne_zero x).mp hx
    exact ⟨q, _, hq0, (mem_f4Picture7Edges_iff s r q _).mpr ⟨hr, rfl⟩⟩
  · rintro ⟨q, w, hq0, hmem⟩
    obtain ⟨hr, _⟩ := (mem_f4Picture7Edges_iff s r q w).mp hmem
    exact ⟨Fin.cast numRoots_F4.symm (Fin.castAdd 44 q),
      (mem_f4DeltaBCD_iff_exists_fin4_ne_zero _).mpr ⟨q, hq0, rfl⟩, hr⟩

end Papers.arxiv_2312_03439
