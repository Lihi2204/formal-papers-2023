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

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.HopfAlgebra.ConnectedFiltered
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Papers.arxiv_2309_05009.HopfAdjCoassoc

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Bialgebras, Connected Gradings, Conilpotency, and Antipodes of `HAdj` and `HAdjExt`

Completes Section 2.3 of Zhou Mai (`arXiv:2309.05009v1`): counit axioms and `Bialgebra`
instances on `HAdj` and `HAdjExt`, edge-degree connected `ℕ`-gradings `hadjGrade` (with
`FiniteDimensional ℂ (hadjGrade n)`) and `hadjExtGrade`, conilpotency of the iterated reduced
coproduct `iterReducedComulAdj` (Proposition 2.9), and the canonical `HopfAlgebra` structures and
Takeuchi antipodes (repaired Equation (2.15)).

## Main declarations

- `Papers.arxiv_2309_05009.instBialgebraHAdj` and `instBialgebraHAdjExt`: bialgebra structures
  `(H_adj, ⊕, {0}, Δ, η)` and `H_{adj(e)}`.
- `Papers.arxiv_2309_05009.forgetExtBialgHom`, `toExtBialgHom`: bialgebra homomorphisms
  relating `HAdjExt` and `HAdj`.
- `Papers.arxiv_2309_05009.hadjGrade`, `instGradedAlgebraHAdj`, `instIsConnectedGradedHAdj`,
  `instFiniteDimensionalHAdjGrade`, `hadjExtGrade`, `instGradedAlgebraHAdjExt`,
  `instIsConnectedGradedHAdjExt`: connected `ℕ`-gradings (`main.tex` lines 3132–3161).
- `Papers.arxiv_2309_05009.reducedComulAdj`, `iterReducedComulAdj`, `iterMulAdj`,
  `prop_2_9_conilpotent`, `reducedComul_iterated_eq_zero`: Proposition 2.9.
- `Papers.arxiv_2309_05009.instHopfAlgebraHAdj`, `instHopfAlgebraHAdjExt`,
  `eq_2_15_antipode_takeuchi`, `eq_2_15_antipode_takeuchi_split`: Takeuchi `HopfAlgebra`
  structures and repaired Eq. (2.15).

## Source correspondence

Formalizes Section 2.3 (`main.tex` lines 1797–1885) and the connected grading setup at the start
of Section 4.1 (`main.tex` lines 3130–3161) of Zhou Mai, *Dual of the Hopf Algebra Consisting of
the Adjacency Matrices*, `arXiv:2309.05009v1`.

## Formalization Notes

1. Equation (2.15) (`main.tex`:1868–1870) writes
   `S({M}) = -{M} + ∑_{n ≥ 1} (-1)^n ⊕^n(Δ̄^{n-1} {M})`
   without excluding `n = 1` (or the unit `{0}`); with `Δ̄^0 = id`, the `n = 1` term equals `-{M}`
   and double-counts `-{M}` (giving `-2{K_2}` on primitive `{K_2}` and `-2{0}` at `{0}`).
   Formalized cleanly on `ker η` using `∑_{n ≥ 1}` (equivalently `-{M} + ∑_{n ≥ 2}`) and `S(1) = 1`
   (counterexample in `ErrataHopfLit.lean`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct DirectSum

/-! ### Counit axioms and `Bialgebra` instances on `HAdjExt` and `HAdj` -/

private lemma extAdmBlocksClass_ne_one_of_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {E : ExtSymMat V} {P : PartialPartition (Finset.univ : Finset V)} (hP : E.mat.IsAdm P)
    (hne : P.parts.Nonempty) : E.admBlocksClass P hP ≠ 1 := by
  intro hEq
  have hdeg : (E.admBlocksClass P hP).degree = 0 := hEq ▸ ExtAdjClass.degree_one
  obtain ⟨B, hBP⟩ := hne
  have hconn : (E.mat.submat B).IsConn := (SymMat.isAdm_iff E.mat P).mp hP B hBP
  have hpos : 0 < (E.mat.submat B).degree :=
    (AdjClass.isConn_ofSymMat _ hconn.noIsolated).mpr hconn |>.degree_pos.trans_eq
      (AdjClass.degree_ofSymMat (E.mat.submat B) hconn.noIsolated)
  have hle : (E.mat.submat B).degree ≤ (E.admBlocksClass P hP).degree := by
    have hdeg_prod : ∀ s : Finset P.parts, ∀ f : P.parts → ExtAdjClass,
        (∏ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hdeg_sum : (E.admBlocksClass P hP).degree =
        ∑ b : P.parts, (E.mat.submat b.1).degree := by
      rw [ExtSymMat.admBlocksClass_def, hdeg_prod]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      exact (ExtAdjClass.degree_ofExtSymMat (E.submat b.1)
        ((SymMat.isAdm_iff E.mat P).mp hP b.1 b.2).noIsolated).trans
        (ExtSymMat.degree_eq (E.submat b.1))
    rw [hdeg_sum]
    exact Finset.single_le_sum (f := fun b : P.parts ↦ (E.mat.submat b.1).degree)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨B, hBP⟩ : P.parts))
  omega

private lemma extContractAdmClass_ne_one_of_ne_univ {V : Type*} [Fintype V] [DecidableEq V]
    {E : ExtSymMat V} (hE : E.IsConn) {P : PartialPartition (Finset.univ : Finset V)}
    (hP : E.mat.IsAdm P) (hne : P.parts ≠ {Finset.univ}) : E.contractAdmClass P ≠ 1 := by
  intro hEq
  have hdeg : (E.contractAdmClass P).degree = 0 := hEq ▸ ExtAdjClass.degree_one
  rw [ExtSymMat.contractAdmClass_def, ExtAdjClass.degree_ofExtSymMat, ExtSymMat.degree_eq] at hdeg
  have hact : E.mat.activeVerts P = Finset.univ :=
    SymMat.activeVerts_eq_univ_of_isConn ((ExtSymMat.isConn_iff E).mp hE) P hP hne
  have hneV : Nonempty V := ((ExtSymMat.isConn_iff E).mp hE).nontrivial.to_nonempty
  obtain ⟨v₀⟩ := hneV
  have hz : blockProj P v₀ ∈ E.mat.activeVerts P := hact.symm ▸ Finset.mem_univ _
  obtain ⟨w, hw⟩ := (SymMat.mem_activeVerts_iff E.mat P (blockProj P v₀)).mp hz
  have htwo := SymMat.two_mul_degree ((E.contractBlocks P).submat (E.mat.activeVerts P)).mat
  rw [hdeg, mul_zero] at htwo
  have hwA : w ∈ E.mat.activeVerts P := hact.symm ▸ Finset.mem_univ w
  have hzero := Finset.sum_eq_zero_iff.mp
    (Finset.sum_eq_zero_iff.mp htwo.symm ⟨blockProj P v₀, hz⟩ (Finset.mem_univ _))
    ⟨w, hwA⟩ (Finset.mem_univ _)
  change (E.contractBlocks P).mat.mat (blockProj P v₀) w = 0 at hzero
  rw [ExtSymMat.contractBlocks_mat] at hzero
  omega

/-- Left counit axiom `(η_e ⊗ id) ∘ Δ_e = lid⁻¹` on `HAdjExt`. -/
theorem comulAdjExtAlgHom_rTensor_counit :
    (Algebra.TensorProduct.map counitAdjExtAlgHom (.id ℂ HAdjExt)).comp comulAdjExtAlgHom =
      (Algebra.TensorProduct.lid ℂ HAdjExt).symm := by
  apply hadjExt_algHom_ext_of_isConn
  intro x hx
  obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep x
  have hEc : E.IsConn := (ExtAdjClass.isConn_ofExtSymMat E hE).mp hx
  have hcomul := comulAdjExtAlgHom_ofExtSymMat_isConn E hEc
  dsimp only at hcomul
  have hEqc : ExtAdjClass.ofExtSymMat E hE =
      ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hEc).noIsolated :=
    ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨ExtMatrixIso.refl _⟩
  rw [AlgHom.comp_apply, hEqc, hcomul, map_add, map_add, map_sum]
  have hxne : ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hEc).noIsolated ≠ 1 := by
    intro h1
    have hc : (ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hEc).noIsolated).IsConn :=
      (ExtAdjClass.isConn_ofExtSymMat E _).mpr hEc
    rw [h1] at hc
    obtain ⟨_, A, hA, hAeq⟩ := ExtAdjClass.exists_rep (1 : ExtAdjClass)
    have hdeg0 : A.degree = 0 := by
      rw [← ExtAdjClass.degree_ofExtSymMat A hA, ← hAeq, ExtAdjClass.degree_one]
    obtain ⟨u, _, _⟩ := ((ExtSymMat.isConn_iff A).mp
      ((ExtAdjClass.isConn_ofExtSymMat A hA).mp (hAeq ▸ hc))).nontrivial
    obtain ⟨w, hw⟩ := (SymMat.noIsolated_iff A.mat).mp hA u
    have h2 := SymMat.two_mul_degree A.mat
    rw [← A.degree_eq, hdeg0, mul_zero] at h2
    have h0 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp h2.symm u (Finset.mem_univ u))
      w (Finset.mem_univ w)
    omega
  have hsum0 : (∑ P ∈ E.mat.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}),
      (Algebra.TensorProduct.map counitAdjExtAlgHom (AlgHom.id ℂ HAdjExt))
        (HAdjExt.single (E.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
          HAdjExt.single (E.contractAdmClass P.1) 1)) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    obtain ⟨_, hne, _⟩ := Finset.mem_filter.mp hP
    rw [Algebra.TensorProduct.map_tmul, counitAdjExtAlgHom_single, one_mul,
      counitAdjExtMonoidHom_of_ne_one (extAdmBlocksClass_ne_one_of_nonempty _ hne),
      TensorProduct.zero_tmul]
  rw [hsum0, add_zero, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    counitAdjExtAlgHom_single, one_mul, counitAdjExtMonoidHom_of_ne_one hxne,
    TensorProduct.zero_tmul, zero_add, map_one, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
  rfl

/-- Right counit axiom `(id ⊗ η_e) ∘ Δ_e = rid⁻¹` on `HAdjExt`. -/
theorem comulAdjExtAlgHom_lTensor_counit :
    (Algebra.TensorProduct.map (.id ℂ HAdjExt) counitAdjExtAlgHom).comp comulAdjExtAlgHom =
      (Algebra.TensorProduct.rid ℂ ℂ HAdjExt).symm := by
  apply hadjExt_algHom_ext_of_isConn
  intro x hx
  obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep x
  have hEc : E.IsConn := (ExtAdjClass.isConn_ofExtSymMat E hE).mp hx
  have hcomul := comulAdjExtAlgHom_ofExtSymMat_isConn E hEc
  dsimp only at hcomul
  have hEqc : ExtAdjClass.ofExtSymMat E hE =
      ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hEc).noIsolated :=
    ExtAdjClass.ofExtSymMat_eq_iff.mpr ⟨ExtMatrixIso.refl _⟩
  rw [AlgHom.comp_apply, hEqc, hcomul, map_add, map_add, map_sum]
  have hxne : ExtAdjClass.ofExtSymMat E ((ExtSymMat.isConn_iff E).mp hEc).noIsolated ≠ 1 := by
    intro h1
    have hdeg := congrArg ExtAdjClass.degree h1
    rw [ExtAdjClass.degree_one, ExtAdjClass.degree_ofExtSymMat, ExtSymMat.degree_eq] at hdeg
    have hnt := ((ExtSymMat.isConn_iff E).mp hEc).nontrivial
    obtain ⟨u⟩ := hnt.to_nonempty
    obtain ⟨w, hw⟩ := (SymMat.noIsolated_iff E.mat).mp
      ((ExtSymMat.isConn_iff E).mp hEc).noIsolated u
    have h2 := SymMat.two_mul_degree E.mat
    rw [hdeg, mul_zero] at h2
    have h0 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp h2.symm u (Finset.mem_univ u))
      w (Finset.mem_univ w)
    omega
  have hsum0 : (∑ P ∈ E.mat.admFinset.attach.filter
      (fun P ↦ P.1.parts.Nonempty ∧ P.1.parts ≠ {Finset.univ}),
      (Algebra.TensorProduct.map (AlgHom.id ℂ HAdjExt) counitAdjExtAlgHom)
        (HAdjExt.single (E.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) 1 ⊗ₜ[ℂ]
          HAdjExt.single (E.contractAdmClass P.1) 1)) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    obtain ⟨_, _, hnu⟩ := Finset.mem_filter.mp hP
    rw [Algebra.TensorProduct.map_tmul, counitAdjExtAlgHom_single, one_mul,
      counitAdjExtMonoidHom_of_ne_one
        (extContractAdmClass_ne_one_of_ne_univ hEc (SymMat.mem_admFinset_iff.mp P.2) hnu),
      TensorProduct.tmul_zero]
  rw [hsum0, add_zero, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, counitAdjExtAlgHom_single, one_mul, counitAdjExtMonoidHom_of_ne_one hxne,
    TensorProduct.tmul_zero, add_zero, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
  rfl

/-- The `ℂ`-bialgebra structure `(H_{adj(e)}, ⊕, {0}, Δ_e, η_e)` on `HAdjExt`
(`main.tex` lines 1873–1885). -/
noncomputable instance instBialgebraHAdjExt : Bialgebra ℂ HAdjExt :=
  Bialgebra.ofAlgHom comulAdjExtAlgHom counitAdjExtAlgHom
    comulAdjExtAlgHom_coassoc comulAdjExtAlgHom_rTensor_counit comulAdjExtAlgHom_lTensor_counit

/-- Left counit axiom `(η ⊗ id) ∘ Δ = lid⁻¹` on `HAdj`. -/
lemma comulAdjAlgHom_rTensor_counit :
    (Algebra.TensorProduct.map counitAdjAlgHom (.id ℂ HAdj)).comp comulAdjAlgHom =
      (Algebra.TensorProduct.lid ℂ HAdj).symm := by
  apply AlgHom.ext
  intro x
  have h := congrArg (Algebra.TensorProduct.map (.id ℂ ℂ) forgetExtAlgHom)
    (AlgHom.congr_fun comulAdjExtAlgHom_rTensor_counit (toExtAlgHom x))
  have hmap : (Algebra.TensorProduct.map (.id ℂ ℂ) forgetExtAlgHom).comp
      (Algebra.TensorProduct.map counitAdjExtAlgHom (.id ℂ HAdjExt)) =
      (Algebra.TensorProduct.map counitAdjAlgHom (.id ℂ HAdj)).comp
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.id_comp, AlgHom.comp_id, AlgHom.id_comp,
      counitAdjAlgHom_comp_forgetExtAlgHom]
  have hL : (Algebra.TensorProduct.map (.id ℂ ℂ) forgetExtAlgHom)
      (((Algebra.TensorProduct.map counitAdjExtAlgHom (.id ℂ HAdjExt)).comp comulAdjExtAlgHom)
        (toExtAlgHom x)) =
      ((Algebra.TensorProduct.map counitAdjAlgHom (.id ℂ HAdj)).comp comulAdjAlgHom) x := by
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply _ (Algebra.TensorProduct.map _ _), hmap,
      AlgHom.comp_apply, ← AlgHom.comp_apply _ comulAdjExtAlgHom,
      forgetExtAlgHom_intertwines_comul, AlgHom.comp_apply, ← AlgHom.comp_apply forgetExtAlgHom,
      forgetExtAlgHom_comp_toExtAlgHom, AlgHom.id_apply]
    rfl
  have hR : (Algebra.TensorProduct.map (.id ℂ ℂ) forgetExtAlgHom)
      (((Algebra.TensorProduct.lid ℂ HAdjExt).symm : HAdjExt →ₐ[ℂ] ℂ ⊗[ℂ] HAdjExt)
        (toExtAlgHom x)) =
      ((Algebra.TensorProduct.lid ℂ HAdj).symm : HAdj →ₐ[ℂ] ℂ ⊗[ℂ] HAdj) x := by
    change (Algebra.TensorProduct.map (.id ℂ ℂ) forgetExtAlgHom)
      ((1 : ℂ) ⊗ₜ[ℂ] toExtAlgHom x) = (1 : ℂ) ⊗ₜ[ℂ] x
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← AlgHom.comp_apply,
      forgetExtAlgHom_comp_toExtAlgHom, AlgHom.id_apply]
  exact hL.symm.trans (h.trans hR)

/-- Right counit axiom `(id ⊗ η) ∘ Δ = rid⁻¹` on `HAdj`. -/
lemma comulAdjAlgHom_lTensor_counit :
    (Algebra.TensorProduct.map (.id ℂ HAdj) counitAdjAlgHom).comp comulAdjAlgHom =
      (Algebra.TensorProduct.rid ℂ ℂ HAdj).symm := by
  apply AlgHom.ext
  intro x
  have h := congrArg (Algebra.TensorProduct.map forgetExtAlgHom (.id ℂ ℂ))
    (AlgHom.congr_fun comulAdjExtAlgHom_lTensor_counit (toExtAlgHom x))
  have hmap : (Algebra.TensorProduct.map forgetExtAlgHom (.id ℂ ℂ)).comp
      (Algebra.TensorProduct.map (.id ℂ HAdjExt) counitAdjExtAlgHom) =
      (Algebra.TensorProduct.map (.id ℂ HAdj) counitAdjAlgHom).comp
        (Algebra.TensorProduct.map forgetExtAlgHom forgetExtAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      AlgHom.comp_id, AlgHom.id_comp, AlgHom.id_comp,
      counitAdjAlgHom_comp_forgetExtAlgHom]
  have hL : (Algebra.TensorProduct.map forgetExtAlgHom (.id ℂ ℂ))
      (((Algebra.TensorProduct.map (.id ℂ HAdjExt) counitAdjExtAlgHom).comp comulAdjExtAlgHom)
        (toExtAlgHom x)) =
      ((Algebra.TensorProduct.map (.id ℂ HAdj) counitAdjAlgHom).comp comulAdjAlgHom) x := by
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply _ (Algebra.TensorProduct.map _ _), hmap,
      AlgHom.comp_apply, ← AlgHom.comp_apply _ comulAdjExtAlgHom,
      forgetExtAlgHom_intertwines_comul, AlgHom.comp_apply, ← AlgHom.comp_apply forgetExtAlgHom,
      forgetExtAlgHom_comp_toExtAlgHom, AlgHom.id_apply]
    rfl
  have hR : (Algebra.TensorProduct.map forgetExtAlgHom (.id ℂ ℂ))
      (((Algebra.TensorProduct.rid ℂ ℂ HAdjExt).symm : HAdjExt →ₐ[ℂ] HAdjExt ⊗[ℂ] ℂ)
        (toExtAlgHom x)) =
      ((Algebra.TensorProduct.rid ℂ ℂ HAdj).symm : HAdj →ₐ[ℂ] HAdj ⊗[ℂ] ℂ) x := by
    change (Algebra.TensorProduct.map forgetExtAlgHom (.id ℂ ℂ))
      (toExtAlgHom x ⊗ₜ[ℂ] (1 : ℂ)) = x ⊗ₜ[ℂ] (1 : ℂ)
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← AlgHom.comp_apply,
      forgetExtAlgHom_comp_toExtAlgHom, AlgHom.id_apply]
  exact hL.symm.trans (h.trans hR)

/-- The `ℂ`-bialgebra structure `(H_adj, ⊕, {0}, Δ, η)` on `HAdj` (`main.tex` line 1809). -/
noncomputable instance instBialgebraHAdj : Bialgebra ℂ HAdj :=
  Bialgebra.ofAlgHom comulAdjAlgHom counitAdjAlgHom
    thm_2_1_coassoc comulAdjAlgHom_rTensor_counit comulAdjAlgHom_lTensor_counit

@[simp]
lemma hadj_comul_def : Coalgebra.comul (R := ℂ) (A := HAdj) = comulAdjAlgHom.toLinearMap := rfl

@[simp]
lemma hadj_counit_def : Coalgebra.counit (R := ℂ) (A := HAdj) = counitAdjAlgHom.toLinearMap := rfl

@[simp]
lemma hadjExt_comul_def :
    Coalgebra.comul (R := ℂ) (A := HAdjExt) = comulAdjExtAlgHom.toLinearMap := rfl

@[simp]
lemma hadjExt_counit_def :
    Coalgebra.counit (R := ℂ) (A := HAdjExt) = counitAdjExtAlgHom.toLinearMap := rfl

/-- Bundled `ℂ`-bialgebra homomorphism `HAdjExt →ₐc[ℂ] HAdj` forgetting external lines. -/
noncomputable def forgetExtBialgHom : HAdjExt →ₐc[ℂ] HAdj :=
  BialgHom.ofAlgHom forgetExtAlgHom counitAdjAlgHom_comp_forgetExtAlgHom
    forgetExtAlgHom_intertwines_comul

/-- Bundled `ℂ`-bialgebra homomorphism `HAdj →ₐc[ℂ] HAdjExt` embedding with `0` external lines. -/
noncomputable def toExtBialgHom : HAdj →ₐc[ℂ] HAdjExt :=
  BialgHom.ofAlgHom toExtAlgHom counitAdjExtAlgHom_comp_toExtAlgHom
    toExtAlgHom_intertwines_comul

/-! ### Connected `ℕ`-gradings on `HAdj` and `HAdjExt` (`main.tex` lines 3130–3161) -/

/-- The degree-`n` homogeneous component `ℋ_{adj, n} = Span_ℂ { {M} | deg {M} = n }` of `HAdj`
(`main.tex` line 3133). -/
noncomputable def hadjGrade (n : ℕ) : Submodule ℂ HAdj :=
  Submodule.span ℂ ((fun x : AdjClass ↦ HAdj.single x 1) '' {x | x.degree = n})

lemma mem_hadjGrade_iff {n : ℕ} {y : HAdj} :
    y ∈ hadjGrade n ↔ ∀ x ∈ y.support, x.degree = n := by
  classical
  constructor
  · intro hy
    refine Submodule.span_induction (fun z hz x hx ↦ ?_)
      (fun x hx ↦ by change x ∈ (0 : HAdj).coeff.support at hx; simp at hx)
      (fun a b _ _ ha hb x hx ↦ ?_) (fun r a _ ha x hx ↦ ?_) hy
    · obtain ⟨w, hw, rfl⟩ := hz
      exact (Finset.mem_singleton.mp (HAdj.support_single_subset hx)) ▸ hw
    · rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · exact ha x h
      · exact hb x h
    · exact ha x (Finsupp.support_smul hx)
  · intro hy
    rw [← HAdj.sum_single y]
    refine sum_mem fun x hx ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hy x hx, rfl⟩)

instance instGradedMonoidHadjGrade : SetLike.GradedMonoid hadjGrade where
  one_mem := mem_hadjGrade_iff.mpr fun x hx ↦ by
    rw [HAdj.one_def] at hx
    rw [Finset.mem_singleton.mp (HAdj.support_single_subset hx)]
    exact AdjClass.degree_one
  mul_mem {p q a b} ha hb := by
    rw [mem_hadjGrade_iff] at ha hb ⊢
    intro z hz
    rw [← HAdj.sum_single a, ← HAdj.sum_single b, Finset.sum_mul_sum] at hz
    change z ∈ (∑ x ∈ a.support, ∑ y ∈ b.support,
      (a.coeff x • HAdj.single x 1) * (b.coeff y • HAdj.single y 1)).coeff.support at hz
    simp_rw [HAdj.smul_single, mul_one, HAdj.single_mul_single, HAdj.coeff_sum, HAdj.coeff_single,
      Finsupp.mem_support_iff, Finset.sum_apply'] at hz
    obtain ⟨x, hx, hzx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨y, hy, hzxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzx
    have hzxy' : x * y = z := by
      by_contra hne
      exact hzxy (Finsupp.single_eq_of_ne (Ne.symm hne))
    rw [← hzxy', AdjClass.degree_mul, ha x hx, hb y hy]

private lemma directSum_of_eq {A : Type*} [AddCommMonoid A] [Module ℂ A] (ℬ : ℕ → Submodule ℂ A)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {a b : A} (ha : a ∈ ℬ d₁) (hb : b ∈ ℬ d₂) (hab : a = b) :
    DirectSum.of (fun n ↦ ℬ n) d₁ ⟨a, ha⟩ = DirectSum.of (fun n ↦ ℬ n) d₂ ⟨b, hb⟩ := by
  subst hd hab
  rfl

/-- Direct-sum grading decomposition `HAdj →ₐ[ℂ] ⨁ n, hadjGrade n`. -/
noncomputable def hadjDecomposeAlgHom : HAdj →ₐ[ℂ] ⨁ n : ℕ, hadjGrade n :=
  HAdj.lift (⨁ n : ℕ, hadjGrade n)
    { toFun := fun x ↦ DirectSum.of (fun n ↦ hadjGrade n) x.degree
        ⟨HAdj.single x 1, mem_hadjGrade_iff.mpr fun z hz ↦
          (Finset.mem_singleton.mp (HAdj.support_single_subset hz)) ▸ rfl⟩
      map_one' := directSum_of_eq hadjGrade AdjClass.degree_one _
        SetLike.GradedOne.one_mem HAdj.single_one_one
      map_mul' x y := by
        rw [DirectSum.of_mul_of]
        refine directSum_of_eq hadjGrade (AdjClass.degree_mul x y) _ _ ?_
        change HAdj.single (x * y) 1 = HAdj.single x 1 * HAdj.single y 1
        rw [HAdj.single_mul_single, one_mul] }

/-- Graded `ℂ`-algebra structure on `HAdj` by edge degree `hadjGrade` (`main.tex` line 3143). -/
noncomputable instance instGradedAlgebraHAdj : GradedAlgebra hadjGrade :=
  GradedAlgebra.ofAlgHom hadjGrade hadjDecomposeAlgHom
    (by
      apply HAdj.algHom_ext
      intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, hadjDecomposeAlgHom, HAdj.lift_single, one_smul]
      simp [DirectSum.coeAlgHom_of])
    (fun n v ↦ by
      have hv : v.1 ∈ hadjGrade n := v.2
      rw [mem_hadjGrade_iff] at hv
      have hdecomp : hadjDecomposeAlgHom v.1 =
          ∑ x ∈ v.1.support.attach,
            DirectSum.lof ℂ ℕ (fun m ↦ hadjGrade m) n
              (v.1.coeff x.1 •
                ⟨HAdj.single x.1 1, Submodule.subset_span ⟨x.1, hv x.1 x.2, rfl⟩⟩) := by
        conv_lhs => rw [← HAdj.sum_single v.1, map_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, map_smul]
        congr 1
        dsimp only [hadjDecomposeAlgHom]
        rw [HAdj.lift_single, one_smul]
        exact directSum_of_eq hadjGrade (hv x.1 x.2) _ _ rfl
      rw [hdecomp, ← map_sum, DirectSum.lof_eq_of]
      congr 1
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach (s := v.1.support) (f := fun a ↦ v.1.coeff a • HAdj.single a 1),
        HAdj.sum_single])

/-- Each graded component `hadjGrade n` is finite-dimensional over `ℂ` (`main.tex` line 3139). -/
instance instFiniteDimensionalHAdjGrade (n : ℕ) : FiniteDimensional ℂ (hadjGrade n) := by
  have hspan : Submodule.span ℂ (Set.range fun x : {x : AdjClass // x.degree = n} ↦
      (⟨HAdj.single x.1 1,
        Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ : hadjGrade n)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ hadjGrade n := hy
    rw [mem_hadjGrade_iff] at hy'
    have hyEq : (⟨y, hy⟩ : hadjGrade n) = ∑ x ∈ y.support.attach,
        y.coeff x.1 • ⟨HAdj.single x.1 1,
          Submodule.subset_span ⟨x.1, hy' x.1 x.2, rfl⟩⟩ := by
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach (s := y.support) (f := fun a ↦ y.coeff a • HAdj.single a 1),
        HAdj.sum_single]
    rw [hyEq]
    refine sum_mem fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1, hy' x.1 x.2⟩,
      rfl⟩)
  have hfin := Module.Finite.span_of_finite ℂ (Set.finite_range
    fun x : {x : AdjClass // x.degree = n} ↦
      (⟨HAdj.single x.1 1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩ : hadjGrade n))
  rw [hspan] at hfin
  exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := hadjGrade n))

private lemma sum_submodule_le_iff_finset {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {K : Submodule R M} :
    (∑ i ∈ s, F i ≤ K) ↔ ∀ i ∈ s, F i ≤ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup, sup_le_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

private lemma mem_sum_submodule_of_mem {ι R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {i : ι} (hi : i ∈ s) {x : M}
    (hx : x ∈ F i) :
    x ∈ ∑ j ∈ s, F j :=
  sum_submodule_le_iff_finset.mp le_rfl i hi hx

private lemma tensor_antidiagonal_mul_mem {A : Type*} [Semiring A] [Algebra ℂ A]
    (ℬ : ℕ → Submodule ℂ A) [SetLike.GradedMonoid ℬ] {p q : ℕ}
    {z₁ z₂ : A ⊗[ℂ] A}
    (hz₁ : z₁ ∈ ∑ ij ∈ Finset.antidiagonal p,
      LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype))
    (hz₂ : z₂ ∈ ∑ ij ∈ Finset.antidiagonal q,
      LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype)) :
    z₁ * z₂ ∈ ∑ ij ∈ Finset.antidiagonal (p + q),
      LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype) := by
  let F : ℕ × ℕ → Submodule ℂ (A ⊗[ℂ] A) := fun ij ↦
    LinearMap.range (_root_.TensorProduct.map (ℬ ij.1).subtype (ℬ ij.2).subtype)
  let T (n : ℕ) : Submodule ℂ (A ⊗[ℂ] A) := ∑ ij ∈ Finset.antidiagonal n, F ij
  have hsingle : ∀ (ab cd : ℕ × ℕ), ab ∈ Finset.antidiagonal p → cd ∈ Finset.antidiagonal q →
      ∀ u₁ ∈ ℬ ab.1, ∀ v₁ ∈ ℬ ab.2, ∀ u₂ ∈ ℬ cd.1, ∀ v₂ ∈ ℬ cd.2,
      (u₁ ⊗ₜ[ℂ] v₁) * (u₂ ⊗ₜ[ℂ] v₂) ∈ T (p + q) := by
    intro ⟨a, b⟩ ⟨c, d⟩ hab hcd u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
    rw [Finset.mem_antidiagonal] at hab hcd
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact mem_sum_submodule_of_mem (s := Finset.antidiagonal (p + q)) (F := F) (i := (a + c, b + d))
      (Finset.mem_antidiagonal.mpr (by omega : (a + c) + (b + d) = p + q))
      ⟨⟨u₁ * u₂, SetLike.GradedMul.mul_mem hu₁ hu₂⟩ ⊗ₜ[ℂ]
        ⟨v₁ * v₂, SetLike.GradedMul.mul_mem hv₁ hv₂⟩, rfl⟩
  have hleft : ∀ (ab : ℕ × ℕ), ab ∈ Finset.antidiagonal p →
      ∀ u₁ ∈ ℬ ab.1, ∀ v₁ ∈ ℬ ab.2, (u₁ ⊗ₜ[ℂ] v₁) * z₂ ∈ T (p + q) := by
    intro ab hab u₁ hu₁ v₁ hv₁
    have hle : ∑ cd ∈ Finset.antidiagonal q, F cd ≤
        (T (p + q)).comap (LinearMap.mulLeft ℂ (u₁ ⊗ₜ[ℂ] v₁)) := by
      refine sum_submodule_le_iff_finset.mpr fun cd hcd ↦ ?_
      rintro _ ⟨t, rfl⟩
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      induction t using TensorProduct.inductionOn with
      | tmul u₂ v₂ => exact hsingle ab cd hab hcd u₁ hu₁ v₁ hv₁ u₂.1 u₂.2 v₂.1 v₂.2
      | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    exact hle hz₂
  have hle : ∑ ab ∈ Finset.antidiagonal p, F ab ≤
      (T (p + q)).comap (LinearMap.mulRight ℂ z₂) := by
    refine sum_submodule_le_iff_finset.mpr fun ab hab ↦ ?_
    rintro _ ⟨t, rfl⟩
    rw [Submodule.mem_comap, LinearMap.mulRight_apply]
    induction t using TensorProduct.inductionOn with
    | tmul u₁ v₁ => exact hleft ab hab u₁.1 u₁.2 v₁.1 v₁.2
    | add x y hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  exact hle hz₁

private lemma adjClass_comul_mem_antidiagonal (x : AdjClass) :
    Coalgebra.comul (R := ℂ) (HAdj.single x 1) ∈
      ∑ ij ∈ Finset.antidiagonal x.degree,
        LinearMap.range
          (_root_.TensorProduct.map (hadjGrade ij.1).subtype (hadjGrade ij.2).subtype) := by
  let P : AdjClass → Prop := fun w ↦
    Coalgebra.comul (R := ℂ) (HAdj.single w 1) ∈
      ∑ ij ∈ Finset.antidiagonal w.degree,
        LinearMap.range
          (_root_.TensorProduct.map (hadjGrade ij.1).subtype (hadjGrade ij.2).subtype)
  let S : Submonoid AdjClass :=
    { carrier := {w : AdjClass | P w}
      one_mem' := by
        change P 1
        dsimp only [P]
        have h0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
        rw [HAdj.single_one_one, Bialgebra.comul_one,
          AdjClass.degree_one, h0, Finset.sum_singleton]
        exact ⟨⟨(1 : HAdj), SetLike.GradedOne.one_mem⟩ ⊗ₜ[ℂ]
          ⟨(1 : HAdj), SetLike.GradedOne.one_mem⟩, rfl⟩
      mul_mem' := fun {a b} ha hb ↦ by
        change P (a * b)
        dsimp only [P]
        have hmul : HAdj.single (a * b) 1 = HAdj.single a 1 * HAdj.single b 1 := by
          rw [HAdj.single_mul_single, one_mul]
        rw [hmul, Bialgebra.comul_mul, AdjClass.degree_mul]
        exact tensor_antidiagonal_mul_mem hadjGrade ha hb }
  have hle : (⊤ : Submonoid AdjClass) ≤ S := by
    rw [← cor_2_2_closure_connClass, Submonoid.closure_le]
    intro w hw
    obtain ⟨_, M, hM, rfl⟩ := AdjClass.exists_rep w
    change P (AdjClass.ofSymMat M hM)
    dsimp only [P]
    rw [hadj_comul_def, AlgHom.toLinearMap_apply, comulAdjAlgHom_single, one_smul,
      comulAdjMonoidHom_ofSymMat, SymMat.comulSum_def]
    refine sum_mem fun Q _ ↦ ?_
    have hQ : M.IsAdm Q.1 := SymMat.mem_admFinset_iff.mp Q.2
    have hdeg_add : (M.admBlocksClass Q.1 hQ).degree + (M.admQuotClass Q.1).degree =
        (AdjClass.ofSymMat M hM).degree := by
      rw [AdjClass.degree_ofSymMat, ← M.degree_contractAdm_add Q.1, add_comm]
      congr 1
      · rw [SymMat.admQuotClass_def, AdjClass.degree_ofSymMat]
      · rw [SymMat.admBlocksClass_def, AdjClass.degree_prod]
        exact Finset.sum_congr rfl fun B _ ↦ AdjClass.degree_ofSymMat _ _
    refine mem_sum_submodule_of_mem (s := Finset.antidiagonal (AdjClass.ofSymMat M hM).degree)
      (i := ((M.admBlocksClass Q.1 hQ).degree, (M.admQuotClass Q.1).degree))
      (Finset.mem_antidiagonal.mpr hdeg_add) ?_
    exact ⟨⟨HAdj.single (M.admBlocksClass Q.1 hQ) 1,
        Submodule.subset_span ⟨_, rfl, rfl⟩⟩ ⊗ₜ[ℂ]
      ⟨HAdj.single (M.admQuotClass Q.1) 1,
        Submodule.subset_span ⟨_, rfl, rfl⟩⟩, rfl⟩
  exact hle trivial

/-- `HAdj` graded by `hadjGrade` is a connected `ℕ`-graded `ℂ`-bialgebra. -/
instance instIsConnectedGradedHAdj : Bialgebra.IsConnectedGraded ℂ hadjGrade where
  grade_zero_le_range := by
    intro y hy
    rw [mem_hadjGrade_iff] at hy
    have hy1 : y = y.coeff 1 • (1 : HAdj) := by
      classical
      apply HAdj.coeff_ext
      intro z
      by_cases hz : z = 1
      · subst hz
        rw [HAdj.one_def, HAdj.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          HAdj.coeff_single, Finsupp.single_eq_same, mul_one]
      · have hzsupp : z ∉ y.support := fun hm ↦ hz (AdjClass.degree_eq_zero_iff.mp (hy z hm))
        have hzero : y.coeff z = 0 := Finsupp.notMem_support_iff.mp hzsupp
        have hsing : (Finsupp.single (1 : AdjClass) (1 : ℂ)) z = 0 := by simp [Ne.symm hz]
        rw [hzero, HAdj.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, HAdj.one_def,
          HAdj.coeff_single, hsing, smul_zero]
    exact ⟨y.coeff 1, by rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← hy1]⟩
  counit_eq_zero_of_mem_pos {n} hn {y} hy := by
    rw [mem_hadjGrade_iff] at hy
    rw [← HAdj.sum_single y, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxne : x ≠ 1 := fun h1 ↦ by
      have h0 : x.degree = 0 := h1 ▸ AdjClass.degree_one
      have hdeg := hy x hx
      omega
    rw [map_smul, hadj_counit_def, AlgHom.toLinearMap_apply, counitAdjAlgHom_single, one_mul,
      counitAdjMonoidHom_of_ne_one hxne, smul_zero]
  comul_mem_antidiagonal {n y} hy := by
    rw [mem_hadjGrade_iff] at hy
    rw [← HAdj.sum_single y, map_sum]
    refine sum_mem fun x hx ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hy x hx ▸ adjClass_comul_mem_antidiagonal x)

/-- Takeuchi conilpotence of `(HAdj, ⊕, {0}, Δ, η)`. -/
instance instTakeuchiConilpotentHAdj : Bialgebra.IsTakeuchiConilpotent ℂ HAdj :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent hadjGrade

/-- Canonical `HopfAlgebra ℂ HAdj` structure induced by the connected grading `hadjGrade`
(`main.tex` line 1848). -/
noncomputable instance instHopfAlgebraHAdj : HopfAlgebra ℂ HAdj :=
  Bialgebra.hopfAlgebraOfConnectedGraded hadjGrade

/-- The degree-`n` homogeneous component `H_{adj(e), n}` of `HAdjExt` by internal edge degree. -/
noncomputable def hadjExtGrade (n : ℕ) : Submodule ℂ HAdjExt :=
  Submodule.span ℂ ((fun x : ExtAdjClass ↦ HAdjExt.single x 1) '' {x | x.degree = n})

lemma mem_hadjExtGrade_iff {n : ℕ} {y : HAdjExt} :
    y ∈ hadjExtGrade n ↔ ∀ x ∈ y.support, x.degree = n := by
  classical
  constructor
  · intro hy
    refine Submodule.span_induction (fun z hz x hx ↦ ?_)
      (fun x hx ↦ by change x ∈ (0 : HAdjExt).coeff.support at hx; simp at hx)
      (fun a b _ _ ha hb x hx ↦ ?_) (fun r a _ ha x hx ↦ ?_) hy
    · obtain ⟨w, hw, rfl⟩ := hz
      exact (Finset.mem_singleton.mp (HAdjExt.support_single_subset hx)) ▸ hw
    · rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
      · exact ha x h
      · exact hb x h
    · exact ha x (Finsupp.support_smul hx)
  · intro hy
    rw [← HAdjExt.sum_single y]
    refine sum_mem fun x hx ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hy x hx, rfl⟩)

instance instGradedMonoidHadjExtGrade : SetLike.GradedMonoid hadjExtGrade where
  one_mem := mem_hadjExtGrade_iff.mpr fun x hx ↦ by
    rw [HAdjExt.one_def] at hx
    rw [Finset.mem_singleton.mp (HAdjExt.support_single_subset hx)]
    exact ExtAdjClass.degree_one
  mul_mem {p q a b} ha hb := by
    rw [mem_hadjExtGrade_iff] at ha hb ⊢
    intro z hz
    rw [← HAdjExt.sum_single a, ← HAdjExt.sum_single b, Finset.sum_mul_sum] at hz
    change z ∈ (∑ x ∈ a.support, ∑ y ∈ b.support,
      (a.coeff x • HAdjExt.single x 1) * (b.coeff y • HAdjExt.single y 1)).coeff.support at hz
    simp_rw [HAdjExt.smul_single, mul_one, HAdjExt.single_mul_single, HAdjExt.coeff_sum,
      HAdjExt.coeff_single, Finsupp.mem_support_iff, Finset.sum_apply'] at hz
    obtain ⟨x, hx, hzx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨y, hy, hzxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzx
    have hzxy' : x * y = z := by
      by_contra hne
      exact hzxy (Finsupp.single_eq_of_ne (Ne.symm hne))
    rw [← hzxy', ExtAdjClass.degree_mul, ha x hx, hb y hy]

/-- Direct-sum grading decomposition `HAdjExt →ₐ[ℂ] ⨁ n, hadjExtGrade n`. -/
noncomputable def hadjExtDecomposeAlgHom : HAdjExt →ₐ[ℂ] ⨁ n : ℕ, hadjExtGrade n :=
  HAdjExt.lift (⨁ n : ℕ, hadjExtGrade n)
    { toFun := fun x ↦ DirectSum.of (fun n ↦ hadjExtGrade n) x.degree
        ⟨HAdjExt.single x 1, mem_hadjExtGrade_iff.mpr fun z hz ↦
          (Finset.mem_singleton.mp (HAdjExt.support_single_subset hz)) ▸ rfl⟩
      map_one' := directSum_of_eq hadjExtGrade ExtAdjClass.degree_one _
        SetLike.GradedOne.one_mem HAdjExt.single_one_one
      map_mul' x y := by
        rw [DirectSum.of_mul_of]
        refine directSum_of_eq hadjExtGrade (ExtAdjClass.degree_mul x y) _ _ ?_
        change HAdjExt.single (x * y) 1 = HAdjExt.single x 1 * HAdjExt.single y 1
        rw [HAdjExt.single_mul_single, one_mul] }

/-- Graded `ℂ`-algebra structure on `HAdjExt` by internal edge degree `hadjExtGrade`. -/
noncomputable instance instGradedAlgebraHAdjExt : GradedAlgebra hadjExtGrade :=
  GradedAlgebra.ofAlgHom hadjExtGrade hadjExtDecomposeAlgHom
    (by
      apply HAdjExt.algHom_ext
      intro x
      rw [AlgHom.comp_apply, AlgHom.id_apply, hadjExtDecomposeAlgHom, HAdjExt.lift_single,
        one_smul]
      simp [DirectSum.coeAlgHom_of])
    (fun n v ↦ by
      have hv : v.1 ∈ hadjExtGrade n := v.2
      rw [mem_hadjExtGrade_iff] at hv
      have hdecomp : hadjExtDecomposeAlgHom v.1 =
          ∑ x ∈ v.1.support.attach,
            DirectSum.lof ℂ ℕ (fun m ↦ hadjExtGrade m) n
              (v.1.coeff x.1 • ⟨HAdjExt.single x.1 1,
                Submodule.subset_span ⟨x.1, hv x.1 x.2, rfl⟩⟩) := by
        conv_lhs => rw [← HAdjExt.sum_single v.1, map_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_smul, map_smul]
        congr 1
        dsimp only [hadjExtDecomposeAlgHom]
        rw [HAdjExt.lift_single, one_smul]
        exact directSum_of_eq hadjExtGrade (hv x.1 x.2) _ _ rfl
      rw [hdecomp, ← map_sum, DirectSum.lof_eq_of]
      congr 1
      apply Subtype.ext
      push_cast
      rw [Finset.sum_attach (s := v.1.support) (f := fun a ↦ v.1.coeff a • HAdjExt.single a 1),
        HAdjExt.sum_single])

private lemma extAdjClass_comul_mem_antidiagonal (x : ExtAdjClass) :
    Coalgebra.comul (R := ℂ) (HAdjExt.single x 1) ∈
      ∑ ij ∈ Finset.antidiagonal x.degree,
        LinearMap.range
          (_root_.TensorProduct.map (hadjExtGrade ij.1).subtype (hadjExtGrade ij.2).subtype) := by
  let P : ExtAdjClass → Prop := fun w ↦
    Coalgebra.comul (R := ℂ) (HAdjExt.single w 1) ∈
      ∑ ij ∈ Finset.antidiagonal w.degree,
        LinearMap.range
          (_root_.TensorProduct.map (hadjExtGrade ij.1).subtype (hadjExtGrade ij.2).subtype)
  let S : Submonoid ExtAdjClass :=
    { carrier := {w : ExtAdjClass | P w}
      one_mem' := by
        change P 1
        dsimp only [P]
        have h0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
        rw [HAdjExt.single_one_one, Bialgebra.comul_one,
          ExtAdjClass.degree_one, h0, Finset.sum_singleton]
        exact ⟨⟨(1 : HAdjExt), SetLike.GradedOne.one_mem⟩ ⊗ₜ[ℂ]
          ⟨(1 : HAdjExt), SetLike.GradedOne.one_mem⟩, rfl⟩
      mul_mem' := fun {a b} ha hb ↦ by
        change P (a * b)
        dsimp only [P]
        have hmul : HAdjExt.single (a * b) 1 = HAdjExt.single a 1 * HAdjExt.single b 1 := by
          rw [HAdjExt.single_mul_single, one_mul]
        rw [hmul, Bialgebra.comul_mul, ExtAdjClass.degree_mul]
        exact tensor_antidiagonal_mul_mem hadjExtGrade ha hb }
  have hle : (⊤ : Submonoid ExtAdjClass) ≤ S := by
    rw [← cor_2_2_ext_closure_isConn, Submonoid.closure_le]
    intro w _
    obtain ⟨_, E, hE, rfl⟩ := ExtAdjClass.exists_rep w
    change P (ExtAdjClass.ofExtSymMat E hE)
    dsimp only [P]
    rw [hadjExt_comul_def, AlgHom.toLinearMap_apply, comulAdjExtAlgHom_single, one_smul,
      comulAdjExtMonoidHom_ofExtSymMat, ExtSymMat.comulSum_def]
    refine sum_mem fun Q _ ↦ ?_
    have hQ : E.mat.IsAdm Q.1 := SymMat.mem_admFinset_iff.mp Q.2
    have hdeg_prod : ∀ s : Finset Q.1.parts, ∀ f : Q.1.parts → ExtAdjClass,
        (∏ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hdeg_add : (E.admBlocksClass Q.1 hQ).degree + (E.contractAdmClass Q.1).degree =
        (ExtAdjClass.ofExtSymMat E hE).degree := by
      rw [ExtAdjClass.degree_ofExtSymMat, ExtSymMat.degree_eq, ← E.mat.degree_contractAdm_add Q.1,
        add_comm]
      congr 1
      · rw [ExtSymMat.contractAdmClass_def, ExtAdjClass.degree_ofExtSymMat, ExtSymMat.degree_eq]
        change ((E.contractBlocks Q.1).mat.submat (E.mat.activeVerts Q.1)).degree =
          (E.mat.contractAdm Q.1).degree
        rw [ExtSymMat.contractBlocks_mat]
        exact congrArg SymMat.degree
          (SymMat.ext (Matrix.ext fun z w ↦ E.mat.contractAdm_mat Q.1 z w)).symm
      · rw [ExtSymMat.admBlocksClass_def, hdeg_prod]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        exact (ExtAdjClass.degree_ofExtSymMat (E.submat B.1)
          ((SymMat.isAdm_iff E.mat Q.1).mp hQ B.1 B.2).noIsolated).trans
          (ExtSymMat.degree_eq (E.submat B.1))
    refine mem_sum_submodule_of_mem (s := Finset.antidiagonal (ExtAdjClass.ofExtSymMat E hE).degree)
      (i := ((E.admBlocksClass Q.1 hQ).degree, (E.contractAdmClass Q.1).degree))
      (Finset.mem_antidiagonal.mpr hdeg_add) ?_
    exact ⟨⟨HAdjExt.single (E.admBlocksClass Q.1 hQ) 1,
        Submodule.subset_span ⟨_, rfl, rfl⟩⟩ ⊗ₜ[ℂ]
      ⟨HAdjExt.single (E.contractAdmClass Q.1) 1,
        Submodule.subset_span ⟨_, rfl, rfl⟩⟩, rfl⟩
  exact hle trivial

/-- `HAdjExt` graded by `hadjExtGrade` is a connected `ℕ`-graded `ℂ`-bialgebra. -/
instance instIsConnectedGradedHAdjExt : Bialgebra.IsConnectedGraded ℂ hadjExtGrade where
  grade_zero_le_range := by
    intro y hy
    rw [mem_hadjExtGrade_iff] at hy
    have hy1 : y = y.coeff 1 • (1 : HAdjExt) := by
      classical
      apply HAdjExt.coeff_ext
      intro z
      by_cases hz : z = 1
      · subst hz
        rw [HAdjExt.one_def, HAdjExt.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          HAdjExt.coeff_single, Finsupp.single_eq_same, mul_one]
      · have hzsupp : z ∉ y.support := fun hm ↦ hz (ExtAdjClass.degree_eq_zero_iff.mp (hy z hm))
        have hzero : y.coeff z = 0 := Finsupp.notMem_support_iff.mp hzsupp
        have hsing : (Finsupp.single (1 : ExtAdjClass) (1 : ℂ)) z = 0 := by simp [Ne.symm hz]
        rw [hzero, HAdjExt.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, HAdjExt.one_def,
          HAdjExt.coeff_single, hsing, smul_zero]
    exact ⟨y.coeff 1, by rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← hy1]⟩
  counit_eq_zero_of_mem_pos {n} hn {y} hy := by
    rw [mem_hadjExtGrade_iff] at hy
    rw [← HAdjExt.sum_single y, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxne : x ≠ 1 := fun h1 ↦ by
      have h0 : x.degree = 0 := h1 ▸ ExtAdjClass.degree_one
      have hdeg := hy x hx
      omega
    rw [map_smul, hadjExt_counit_def, AlgHom.toLinearMap_apply, counitAdjExtAlgHom_single,
      one_mul, counitAdjExtMonoidHom_of_ne_one hxne, smul_zero]
  comul_mem_antidiagonal {n y} hy := by
    rw [mem_hadjExtGrade_iff] at hy
    rw [← HAdjExt.sum_single y, map_sum]
    refine sum_mem fun x hx ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hy x hx ▸ extAdjClass_comul_mem_antidiagonal x)

/-- Takeuchi conilpotence of `HAdjExt`. -/
instance instTakeuchiConilpotentHAdjExt : Bialgebra.IsTakeuchiConilpotent ℂ HAdjExt :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent hadjExtGrade

/-- Canonical `HopfAlgebra ℂ HAdjExt` structure (`main.tex` line 1884). -/
noncomputable instance instHopfAlgebraHAdjExt : HopfAlgebra ℂ HAdjExt :=
  Bialgebra.hopfAlgebraOfConnectedGraded hadjExtGrade

/-! ### Iterated reduced coproduct, Proposition 2.9, and Takeuchi antipode (Eq. (2.15)) -/

/-- Bundled `(n + 1)`-fold tensor product `HAdj^{⊗ (n + 1)}` together with its `AddCommMonoid` and
`Module ℂ` instances via a single recursion on `n`. -/
@[expose]
noncomputable def iterTensorPack :
    ℕ → Σ (T : Type) (_ : AddCommMonoid T), Module ℂ T
  | 0 => ⟨HAdj, inferInstance, inferInstance⟩
  | n + 1 =>
    let ih := iterTensorPack n
    let : AddCommMonoid ih.1 := ih.2.1
    let : Module ℂ ih.1 := ih.2.2
    ⟨HAdj ⊗[ℂ] ih.1, inferInstance, inferInstance⟩

/-- Iterated `(n + 1)`-fold tensor product `HAdj^{⊗ (n + 1)}` over `ℂ`. -/
abbrev IterTensorAdj (n : ℕ) : Type := (iterTensorPack n).1

noncomputable instance instAddCommMonoidIterTensorAdj (n : ℕ) :
    AddCommMonoid (IterTensorAdj n) :=
  (iterTensorPack n).2.1

noncomputable instance instModuleIterTensorAdj (n : ℕ) : Module ℂ (IterTensorAdj n) :=
  (iterTensorPack n).2.2

/-- The reduced coproduct `Δ̄ = (Φ ⊗ Φ) ∘ Δ : HAdj →ₗ[ℂ] HAdj ⊗[ℂ] HAdj`, which equals
`Δ x - x ⊗ {0} - {0} ⊗ x` on `ker η` (`main.tex` line 1817). -/
@[expose]
noncomputable def reducedComulAdj : HAdj →ₗ[ℂ] HAdj ⊗[ℂ] HAdj :=
  _root_.TensorProduct.map (Bialgebra.augEnd ℂ HAdj) (Bialgebra.augEnd ℂ HAdj) ∘ₗ
    Coalgebra.comul (R := ℂ) (A := HAdj)

lemma reducedComulAdj_apply_of_counit_eq_zero {x : HAdj}
    (hx : Coalgebra.counit (R := ℂ) x = 0) :
    reducedComulAdj x = Coalgebra.comul (R := ℂ) x - x ⊗ₜ[ℂ] (1 : HAdj) - (1 : HAdj) ⊗ₜ[ℂ] x := by
  have h := Bialgebra.comul_eq_tmul_one_add_one_tmul_add_map_augEnd_of_counit_eq_zero hx
  rw [reducedComulAdj, LinearMap.comp_apply]
  conv_rhs => rw [h]
  abel

@[simp]
lemma reducedComulAdj_one : reducedComulAdj (1 : HAdj) = 0 := by
  rw [reducedComulAdj, LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    _root_.TensorProduct.map_tmul]
  simp

lemma reducedComulAdj_comp_augEnd :
    reducedComulAdj ∘ₗ Bialgebra.augEnd ℂ HAdj = reducedComulAdj := by
  apply hadj_linearMap_ext
  intro x
  have hsplit := Bialgebra.eq_algebraMap_counit_add_augEnd (R := ℂ) (HAdj.single x 1)
  conv_rhs => rw [hsplit]
  rw [LinearMap.comp_apply, map_add, Algebra.algebraMap_eq_smul_one, map_smul, reducedComulAdj_one,
    smul_zero, zero_add]

lemma reducedComulAdj_coassoc :
    (_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj).toLinearMap ∘ₗ
        (_root_.TensorProduct.map reducedComulAdj LinearMap.id) ∘ₗ reducedComulAdj =
      (_root_.TensorProduct.map LinearMap.id reducedComulAdj) ∘ₗ reducedComulAdj := by
  let Φ := Bialgebra.augEnd ℂ HAdj
  have hL : (_root_.TensorProduct.map reducedComulAdj LinearMap.id) ∘ₗ reducedComulAdj =
      (_root_.TensorProduct.map (_root_.TensorProduct.map Φ Φ) Φ) ∘ₗ
        (_root_.TensorProduct.map (Coalgebra.comul (R := ℂ) (A := HAdj)) LinearMap.id) ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdj) := by
    change (_root_.TensorProduct.map reducedComulAdj LinearMap.id) ∘ₗ
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ)) = _
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
      reducedComulAdj_comp_augEnd]
    change (_root_.TensorProduct.map ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ))
        (Φ ∘ₗ LinearMap.id)) ∘ₗ Coalgebra.comul (R := ℂ) = _
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc]
  have hR : (_root_.TensorProduct.map LinearMap.id reducedComulAdj) ∘ₗ reducedComulAdj =
      (_root_.TensorProduct.map Φ (_root_.TensorProduct.map Φ Φ)) ∘ₗ
        (_root_.TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := HAdj))) ∘ₗ
          Coalgebra.comul (R := ℂ) (A := HAdj) := by
    change (_root_.TensorProduct.map LinearMap.id reducedComulAdj) ∘ₗ
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ)) = _
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, LinearMap.id_comp,
      reducedComulAdj_comp_augEnd]
    change (_root_.TensorProduct.map (Φ ∘ₗ LinearMap.id)
        ((_root_.TensorProduct.map Φ Φ) ∘ₗ Coalgebra.comul (R := ℂ))) ∘ₗ
        Coalgebra.comul (R := ℂ) = _
    rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc]
  have hassoc_nat : (_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj).toLinearMap ∘ₗ
      (_root_.TensorProduct.map (_root_.TensorProduct.map Φ Φ) Φ) =
      (_root_.TensorProduct.map Φ (_root_.TensorProduct.map Φ Φ)) ∘ₗ
        (_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj).toLinearMap := by
    apply TensorProduct.ext_threefold; intro a b c; rfl
  rw [hL, hR, ← LinearMap.comp_assoc, hassoc_nat, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.rTensor_def, ← LinearMap.lTensor_def]
  exact Coalgebra.coassoc (R := ℂ) (A := HAdj)

/-- Left tensor step `Δ̄ ⊗ id^{⊗ n}` for `iterReducedComulAdj`. -/
@[expose]
noncomputable def stepLeftIter :
    (n : ℕ) → IterTensorAdj n →ₗ[ℂ] IterTensorAdj (n + 1)
  | 0 => reducedComulAdj
  | n + 1 =>
    (_root_.TensorProduct.assoc ℂ HAdj HAdj (IterTensorAdj n)).toLinearMap ∘ₗ
      _root_.TensorProduct.map reducedComulAdj LinearMap.id

/-- The `n`-th iterated reduced coproduct `Δ̄^n : HAdj →ₗ[ℂ] IterTensorAdj n`
(`main.tex` line 1837), where `iterReducedComulAdj 0 = id` and
`iterReducedComulAdj (n + 1) = (Δ̄ ⊗ 1^{⊗ n}) ∘ Δ̄^n`. -/
@[expose]
noncomputable def iterReducedComulAdj : (n : ℕ) → HAdj →ₗ[ℂ] IterTensorAdj n
  | 0 => LinearMap.id
  | n + 1 => stepLeftIter n ∘ₗ iterReducedComulAdj n

lemma iterReducedComulAdj_zero : iterReducedComulAdj 0 = LinearMap.id := rfl

lemma iterReducedComulAdj_zero_apply (x : HAdj) : iterReducedComulAdj 0 x = x := rfl

lemma iterReducedComulAdj_one : iterReducedComulAdj 1 = reducedComulAdj := by
  apply LinearMap.ext
  intro x
  rfl

lemma iterReducedComulAdj_succ_apply (n : ℕ) (x : HAdj) :
    iterReducedComulAdj (n + 1) x =
      (_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n)) (reducedComulAdj x) := by
  induction n generalizing x with
  | zero =>
    change reducedComulAdj x =
      (_root_.TensorProduct.map (LinearMap.id : HAdj →ₗ[ℂ] HAdj)
        (LinearMap.id : HAdj →ₗ[ℂ] HAdj)) (reducedComulAdj x)
    rw [_root_.TensorProduct.map_id, LinearMap.id_apply]
  | succ n ih =>
    have hstep : ∀ t : HAdj ⊗[ℂ] HAdj,
        stepLeftIter (n + 1) ((_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n)) t) =
          (_root_.TensorProduct.map LinearMap.id
            (_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n)))
            ((_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj)
              ((_root_.TensorProduct.map reducedComulAdj LinearMap.id) t)) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        change ((_root_.TensorProduct.assoc ℂ HAdj HAdj (IterTensorAdj n)).toLinearMap ∘ₗ
          _root_.TensorProduct.map reducedComulAdj LinearMap.id)
          ((_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n)) (a ⊗ₜ[ℂ] b)) = _
        rw [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul,
          LinearMap.id_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
        generalize reducedComulAdj a = w
        induction w using TensorProduct.inductionOn with
        | tmul a₁ a₂ => rfl
        | add u v hu hv =>
          simp only [_root_.TensorProduct.add_tmul, map_add, hu, hv]
      | add u v hu hv =>
        rw [map_add]
        exact (map_add (stepLeftIter (n + 1)) _ _).trans
          (by rw [hu, hv]; simp only [map_add]; rfl)
    have hcomp2 : ∀ t : HAdj ⊗[ℂ] HAdj,
        (_root_.TensorProduct.map (LinearMap.id : HAdj →ₗ[ℂ] HAdj)
          (_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n)))
          ((_root_.TensorProduct.map LinearMap.id reducedComulAdj) t) =
        (_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj (n + 1))) t := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [_root_.TensorProduct.map_tmul, LinearMap.id_apply]
        congr 1
        exact (ih b).symm
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        rfl
    have h0 : iterReducedComulAdj (n + 1 + 1) x =
        stepLeftIter (n + 1) (iterReducedComulAdj (n + 1) x) := rfl
    have hco : (_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj)
        ((_root_.TensorProduct.map reducedComulAdj LinearMap.id) (reducedComulAdj x)) =
        (_root_.TensorProduct.map LinearMap.id reducedComulAdj) (reducedComulAdj x) :=
      LinearMap.congr_fun reducedComulAdj_coassoc x
    rw [h0, ih x, hstep (reducedComulAdj x), hco, hcomp2 (reducedComulAdj x)]

lemma iterReducedComulAdj_succ_eq_right (n : ℕ) :
    iterReducedComulAdj (n + 1) =
      _root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n) ∘ₗ reducedComulAdj :=
  LinearMap.ext (iterReducedComulAdj_succ_apply n)

/-- Iterated `(n + 1)`-fold multiplication `⊕^{n+1} : IterTensorAdj n →ₗ[ℂ] HAdj`
(`main.tex` line 1855). -/
@[expose]
noncomputable def iterMulAdj : (n : ℕ) → IterTensorAdj n →ₗ[ℂ] HAdj
  | 0 => LinearMap.id
  | n + 1 => LinearMap.mul' ℂ HAdj ∘ₗ _root_.TensorProduct.map LinearMap.id (iterMulAdj n)

private lemma iterMulAdj_zero_apply (x : HAdj) : iterMulAdj 0 x = x := rfl

private lemma iterMulAdj_succ_apply (n : ℕ) (z : HAdj ⊗[ℂ] IterTensorAdj n) :
    iterMulAdj (n + 1) z =
      LinearMap.mul' ℂ HAdj ((_root_.TensorProduct.map LinearMap.id (iterMulAdj n)) z) :=
  rfl

private lemma iterMulAdj_iterReducedComulAdj_eq_augEndConvPow :
    ∀ (n : ℕ) (x : HAdj), Coalgebra.counit (R := ℂ) x = 0 →
      iterMulAdj n (iterReducedComulAdj n x) = Bialgebra.augEndConvPow ℂ HAdj (n + 1) x
  | 0, x, hx => by
    rw [iterReducedComulAdj_zero_apply, iterMulAdj_zero_apply,
      show (0 + 1 : ℕ) = 1 from rfl, Bialgebra.augEndConvPow_one]
    exact (Bialgebra.augEnd_eq_self_of_counit_eq_zero hx).symm
  | n + 1, x, hx => by
    rw [iterReducedComulAdj_succ_apply, iterMulAdj_succ_apply]
    rw [← LinearMap.comp_apply (f := _root_.TensorProduct.map LinearMap.id (iterMulAdj n))
      (g := _root_.TensorProduct.map LinearMap.id (iterReducedComulAdj n))]
    rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp]
    have hmid : iterMulAdj n ∘ₗ iterReducedComulAdj n ∘ₗ Bialgebra.augEnd ℂ HAdj =
        Bialgebra.augEndConvPow ℂ HAdj (n + 1) := by
      refine LinearMap.ext fun y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        iterMulAdj_iterReducedComulAdj_eq_augEndConvPow n _ (Bialgebra.counit_augEnd y)]
      have hy : y = algebraMap ℂ HAdj (Coalgebra.counit (R := ℂ) y) + Bialgebra.augEnd ℂ HAdj y :=
        Bialgebra.eq_algebraMap_counit_add_augEnd y
      conv_rhs => rw [hy, map_add, Bialgebra.augEndConvPow_succ_algebraMap, zero_add]
    rw [reducedComulAdj, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply
      (f := _root_.TensorProduct.map LinearMap.id (iterMulAdj n ∘ₗ iterReducedComulAdj n))
      (g := _root_.TensorProduct.map (Bialgebra.augEnd ℂ HAdj) (Bialgebra.augEnd ℂ HAdj))]
    rw [← _root_.TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_assoc, hmid,
      Bialgebra.augEndConvPow_succ (n + 1), LinearMap.convMul_apply]

/-- Cumulative edge-degree filtration `∑_{i ≤ n} hadjGrade i` on `HAdj`. -/
noncomputable def hadjFiltration (n : ℕ) : Submodule ℂ HAdj :=
  ∑ i ∈ Finset.range (n + 1), hadjGrade i

/-- Connectedness of the cumulative edge-degree filtration `hadjFiltration`. -/
lemma isConnectedFiltration_hadjFiltration :
    Bialgebra.IsConnectedFiltration ℂ hadjFiltration :=
  Bialgebra.IsConnectedGraded.isConnectedFiltration hadjGrade

/-- On every positive augmentation-filtration stage, `iterReducedComulAdj (n + 1)` vanishes. -/
theorem iterReducedComulAdj_eq_zero_of_mem_augFiltration :
    ∀ (n : ℕ) {x : HAdj},
      x ∈ Bialgebra.augFiltration ℂ hadjFiltration (n + 1) →
      iterReducedComulAdj (n + 1) x = 0 := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjFiltration := isConnectedFiltration_hadjFiltration
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Bialgebra.mem_augFiltration_iff] at hx
    have hmem := Bialgebra.map_augEnd_comul_mem_augFiltration hadjFiltration hx.1
    have hempty : (Finset.antidiagonal 1).filter (fun pq : ℕ × ℕ ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2) = ∅ := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty, iff_false]
      omega
    have hbot : (0 : Submodule ℂ (HAdj ⊗[ℂ] HAdj)) = ⊥ := rfl
    rw [hempty, Finset.sum_empty, hbot, Submodule.mem_bot] at hmem
    exact hmem
  | succ n ih =>
    intro x hx
    rw [Bialgebra.mem_augFiltration_iff] at hx
    have hmem := Bialgebra.map_augEnd_comul_mem_augFiltration hadjFiltration hx.1
    rw [iterReducedComulAdj_succ_apply]
    change (_root_.TensorProduct.map LinearMap.id (iterReducedComulAdj (n + 1)))
      (reducedComulAdj x) = 0
    rw [← LinearMap.mem_ker]
    have hle : ∑ pq ∈ (Finset.antidiagonal (n + 1 + 1)).filter
        (fun pq : ℕ × ℕ ↦ 1 ≤ pq.1 ∧ 1 ≤ pq.2),
        LinearMap.range (_root_.TensorProduct.map
          (Bialgebra.augFiltration ℂ hadjFiltration pq.1).subtype
          (Bialgebra.augFiltration ℂ hadjFiltration pq.2).subtype) ≤
        LinearMap.ker (_root_.TensorProduct.map (LinearMap.id : HAdj →ₗ[ℂ] HAdj)
          (iterReducedComulAdj (n + 1))) := by
      refine sum_submodule_le_iff_finset.mpr fun pq hpq ↦ ?_
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hpq
      rintro _ ⟨t, rfl⟩
      rw [LinearMap.mem_ker]
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply]
        have hv : v.1 ∈ Bialgebra.augFiltration ℂ hadjFiltration (n + 1) :=
          Bialgebra.augFiltration_mono
            (Bialgebra.IsConnectedFiltration.mono (R := ℂ) (F := hadjFiltration))
            (by omega : pq.2 ≤ n + 1) v.2
        rw [ih hv, TensorProduct.tmul_zero]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    exact hle hmem

/-- Explicit degree bound for conilpotency on any connected basis element `{M}`
(`main.tex` Proposition 2.9). -/
theorem reducedComul_iterated_eq_zero {x : AdjClass} (hx : x.IsConn) :
    1 ≤ x.degree ∧ iterReducedComulAdj x.degree (HAdj.single x 1) = 0 := by
  have hpos : 1 ≤ x.degree := hx.degree_pos
  refine ⟨hpos, ?_⟩
  have : Bialgebra.IsConnectedFiltration ℂ hadjFiltration := isConnectedFiltration_hadjFiltration
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.degree ≠ 0)
  rw [hk]
  refine iterReducedComulAdj_eq_zero_of_mem_augFiltration k ?_
  rw [Bialgebra.mem_augFiltration_iff]
  refine ⟨?_, ?_⟩
  · refine mem_sum_submodule_of_mem (s := Finset.range (k + 1 + 1)) (i := x.degree)
      (Finset.mem_range.mpr (by omega)) ?_
    exact Submodule.subset_span ⟨x, rfl, rfl⟩
  · rw [hadj_counit_def, AlgHom.toLinearMap_apply, counitAdjAlgHom_single, one_mul,
      counitAdjMonoidHom_of_ne_one hx.ne_one]

/-- Proposition 2.9 (`main.tex` lines 1823–1844): `Δ̄` is conilpotent on `ker η`, i.e., every
element of the augmentation ideal is annihilated by some positive iterate
`iterReducedComulAdj n`. -/
theorem prop_2_9_conilpotent :
    ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := ℂ) (A := HAdj)),
      ∃ n : ℕ, 1 ≤ n ∧ iterReducedComulAdj n x = 0 := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjFiltration := isConnectedFiltration_hadjFiltration
  intro x hx
  obtain ⟨n, hn⟩ := Bialgebra.IsConnectedFiltration.exhaustive (R := ℂ) (F := hadjFiltration) x
  have hmem : x ∈ Bialgebra.augFiltration ℂ hadjFiltration (n + 1) := by
    rw [Bialgebra.mem_augFiltration_iff]
    exact ⟨Bialgebra.IsConnectedFiltration.mono (R := ℂ) (F := hadjFiltration) (Nat.le_succ n) hn,
      LinearMap.mem_ker.mp hx⟩
  exact ⟨n + 1, Nat.le_add_left 1 n, iterReducedComulAdj_eq_zero_of_mem_augFiltration n hmem⟩

/-- Takeuchi antipode formula in terms of `iterMulAdj` and `iterReducedComulAdj`
(repaired Equation (2.15), `main.tex` lines 1868–1871): on `x ∈ ker η` of filtration degree `N`,
`S(x) = ∑_{n=1}^N (-1)^n ⊕^n(Δ̄^{n-1} x)`. -/
theorem eq_2_15_antipode_takeuchi {x : HAdj}
    (hx : Coalgebra.counit (R := ℂ) x = 0) {N : ℕ}
    (hxN : x ∈ ∑ i ∈ Finset.range (N + 1), hadjGrade i) :
    HopfAlgebra.antipode ℂ x =
      ∑ n ∈ Finset.Icc 1 N, (-1 : ℤ) ^ n • iterMulAdj (n - 1) (iterReducedComulAdj (n - 1) x) := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjFiltration := isConnectedFiltration_hadjFiltration
  change Bialgebra.takeuchiAntipode ℂ HAdj x = _
  rw [Bialgebra.takeuchiAntipode_apply_of_mem_filtration hadjFiltration hxN,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N)]
  have h0 : (-1 : ℤ) ^ 0 • Bialgebra.augEndConvPow ℂ HAdj 0 x = 0 := by
    rw [pow_zero, one_zsmul, Bialgebra.augEndConvPow_zero_apply, hx, map_zero]
  rw [h0, zero_add, show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from rfl]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [show (k + 1) - 1 = k from Nat.add_sub_cancel k 1]
  rw [iterMulAdj_iterReducedComulAdj_eq_augEndConvPow k x hx]

/-- Repaired Equation (2.15) split as `-x + ∑_{n=2}^N (-1)^n ⊕^n(Δ̄^{n-1} x)` for `x ∈ ker η`
(avoiding the paper's `n ≥ 1` double-counting of `-x`), alongside `S(1) = 1`. -/
theorem eq_2_15_antipode_takeuchi_split {x : HAdj}
    (hx : Coalgebra.counit (R := ℂ) x = 0) {N : ℕ}
    (hxN : x ∈ ∑ i ∈ Finset.range (N + 1), hadjGrade i) :
    HopfAlgebra.antipode ℂ x =
      -x + ∑ n ∈ Finset.Icc 2 N,
        (-1 : ℤ) ^ n • iterMulAdj (n - 1) (iterReducedComulAdj (n - 1) x) := by
  have : Bialgebra.IsConnectedFiltration ℂ hadjFiltration := isConnectedFiltration_hadjFiltration
  rw [eq_2_15_antipode_takeuchi hx hxN]
  rcases N with _ | N
  · have hx0 : x ∈ hadjFiltration 0 := hxN
    obtain ⟨r, rfl⟩ := Bialgebra.IsConnectedFiltration.zero_le_range
      (R := ℂ) (F := hadjFiltration) hx0
    have hr : r = 0 := by simpa using hx
    simp [hr]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos N⟩)]
    have h1 : (-1 : ℤ) ^ 1 • iterMulAdj (1 - 1) (iterReducedComulAdj (1 - 1) x) = -x := by
      rw [show (1 - 1 : ℕ) = 0 from rfl, iterReducedComulAdj_zero_apply, iterMulAdj_zero_apply]
      simp
    have herase : Finset.Icc 1 (N + 1) \ {1} = Finset.Icc 2 (N + 1) := by
      ext m; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [h1, Finset.erase_eq, herase]

/-- Repaired Equation (2.15) on any connected generator `{M} ∈ HAdj`. -/
theorem eq_2_15_antipode_takeuchi_of_isConn {x : AdjClass} (hx : x.IsConn) :
    let e : HAdj := HAdj.single x 1
    HopfAlgebra.antipode ℂ e =
      -e + ∑ n ∈ Finset.Icc 2 x.degree,
        (-1 : ℤ) ^ n • iterMulAdj (n - 1) (iterReducedComulAdj (n - 1) e) := by
  intro e
  refine eq_2_15_antipode_takeuchi_split ?_ ?_
  · rw [hadj_counit_def, AlgHom.toLinearMap_apply, counitAdjAlgHom_single, one_mul,
      counitAdjMonoidHom_of_ne_one hx.ne_one]
  · exact mem_sum_submodule_of_mem (s := Finset.range (x.degree + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_self x.degree)) (Submodule.subset_span ⟨x, rfl, rfl⟩)

end Papers.arxiv_2309_05009

