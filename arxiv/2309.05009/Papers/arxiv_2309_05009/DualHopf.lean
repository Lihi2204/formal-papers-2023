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

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2309_05009.HopfAdjAntipode

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel

/-!
# The Graded Dual Hopf Algebra `HAdjDual` and Primitive Elements

Formalizes Section 4.1 (`main.tex` lines 3120–3316) of Zhou Mai (`arXiv:2309.05009v1`): the
graded dual Hopf algebra `HAdjDual` (`ℋ_{adj}^* = ⨁_{n ≥ 0} ℋ_{adj, n}^*`, Eq. (4.1)), the dual
basis `dualBasis` (`f_{\{M\}}`) and `hadjDualBasis`, the pairing `dualPair` intertwining algebra
and coalgebra operations with `HAdj`, the connected grading `hadjDualGrade`, Takeuchi
conilpotency and `HopfAlgebra ℂ HAdjDual`, repaired Proposition 4.1 / Equation (4.2) with its
multiplicity-weighted subset formula, Corollary 4.1, and Equation (4.3).

## Formalization Notes

1. Proposition 4.1 / Equation (4.2) (`main.tex` lines 3214–3228) indexes the coproduct of
   `f_{\{M\}}` for `{M} = ⨁_{i=1}^k {M_i}` by proper nonempty subsets `I ⊂ [k]`. When connected
   components repeat with multiplicities `μ(a) > 1`, distinct subsets `I` yield the same pair
   `({N_1}, {N_2})`, overcounting `f_{\{N_1\}} ⊗ f_{\{N_2\}}` by `∏_a \binom{μ(a)}{μ_1(a)}`.
   `prop_4_1_comul_dualBasis` gives the exact sum over `x.factorPairs`,
   `prop_4_1_eq_4_2_of_injective` proves equality when components are distinct, and
   `prop_4_1_repeated_ne_comul` gives the `k = 2` counterexample when a component repeats.
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators TensorProduct DirectSum

/-! ### Ambient direct-sum dual operations and `HAdjDual` ring/algebra carrier -/

private abbrev DS : Type := ⨁ n : ℕ, Module.Dual ℂ (hadjGrade n)
private lemma single_mem_hadjGrade (x : AdjClass) : HAdj.single x 1 ∈ hadjGrade x.degree :=
  mem_hadjGrade_iff.mpr fun _ hz ↦ (Finset.mem_singleton.mp (HAdj.support_single_subset hz)) ▸ rfl
private noncomputable def directSumDualToDual :
    DS →ₗ[ℂ] Module.Dual ℂ (⨁ m : ℕ, hadjGrade m) :=
  DirectSum.toModule ℂ ℕ (Module.Dual ℂ (⨁ m : ℕ, hadjGrade m))
    fun n ↦ (DirectSum.component ℂ ℕ (fun m ↦ hadjGrade m) n).dualMap
private lemma directSumDualToDual_lof (v : DS) (m : ℕ) (x : hadjGrade m) :
    directSumDualToDual v (DirectSum.lof ℂ ℕ (fun k ↦ hadjGrade k) m x) = v m x := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | of n φ =>
    rw [← DirectSum.lof_eq_of ℂ, directSumDualToDual, DirectSum.toModule_lof,
      LinearMap.dualMap_apply, DirectSum.component.of]
    by_cases h : m = n
    · subst h; simp [DirectSum.lof_eq_of]
    · simp only [h, ↓reduceDIte, map_zero]
      rw [DirectSum.apply_eq_component ℂ, DirectSum.component.of,
        dite_eq_right_iff.mpr fun hm ↦ (h hm.symm).elim, LinearMap.zero_apply]
  | add _ _ hv₁ hv₂ => simp [hv₁, hv₂]
private noncomputable def dualPairDS : DS →ₗ[ℂ] Module.Dual ℂ HAdj :=
  (DirectSum.decomposeLinearEquiv hadjGrade).toLinearMap.dualMap ∘ₗ directSumDualToDual
private lemma dualPairDS_of_mem_hadjGrade {n : ℕ} {a : HAdj} (ha : a ∈ hadjGrade n) (v : DS) :
    dualPairDS v a = v n ⟨a, ha⟩ := by
  rw [dualPairDS, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem hadjGrade ha,
    ← DirectSum.lof_eq_of ℂ]; exact directSumDualToDual_lof v n ⟨a, ha⟩
private lemma dualPairDS_injective : Function.Injective dualPairDS := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  apply DirectSum.ext_component ℂ; intro n; ext ⟨a, ha⟩; change v n ⟨a, ha⟩ = 0
  rw [← dualPairDS_of_mem_hadjGrade ha v, LinearMap.mem_ker.mp hv, LinearMap.zero_apply]
private noncomputable def dualBasisGrade (x : AdjClass) : Module.Dual ℂ (hadjGrade x.degree) :=
  { toFun := fun v ↦ v.1.coeff x, map_add' := fun _ _ ↦ by simp,
    map_smul' := fun _ _ ↦ by simp }
private noncomputable def dualBasisDS (x : AdjClass) : DS :=
  DirectSum.lof ℂ ℕ (fun n ↦ Module.Dual ℂ (hadjGrade n)) x.degree (dualBasisGrade x)
private lemma dualBasisDS_self (x : AdjClass) : dualBasisDS x x.degree = dualBasisGrade x := by
  rw [dualBasisDS, DirectSum.lof_apply]
private lemma dualBasisDS_ne (x : AdjClass) {m : ℕ} (hm : m ≠ x.degree) :
    dualBasisDS x m = 0 := by
  rw [dualBasisDS, DirectSum.apply_eq_component ℂ, DirectSum.component.of]
  exact dite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim
private lemma dualPairDS_dualBasisDS_apply (x : AdjClass) (a : HAdj) :
    dualPairDS (dualBasisDS x) a = a.coeff x := by
  classical
  have h : ∀ y : AdjClass,
      dualPairDS (dualBasisDS x) (HAdj.single y 1) = (HAdj.single y 1).coeff x := fun y ↦ by
    rw [HAdj.coeff_single]
    by_cases hdeg : y.degree = x.degree
    · rw [dualPairDS_of_mem_hadjGrade (hdeg ▸ single_mem_hadjGrade y), dualBasisDS_self]; rfl
    · have hxy : x ≠ y := fun h ↦ hdeg (h ▸ rfl)
      rw [dualPairDS_of_mem_hadjGrade (single_mem_hadjGrade y), dualBasisDS_ne x hdeg,
        LinearMap.zero_apply, Finsupp.single_eq_of_ne hxy]
  exact LinearMap.congr_fun (hadj_linearMap_ext (f := dualPairDS (dualBasisDS x))
    (g := Finsupp.lapply x ∘ₗ HAdj.coeffLinearEquiv.toLinearMap) h) a
private lemma dualPairDS_oneDS : dualPairDS (dualBasisDS 1) = Coalgebra.counit (R := ℂ) := by
  classical
  refine hadj_linearMap_ext fun y ↦ ?_
  rw [dualPairDS_dualBasisDS_apply, HAdj.coeff_single, hadj_counit_def, AlgHom.toLinearMap_apply,
    counitAdjAlgHom_single, one_mul]
  by_cases hy : y = 1
  · subst hy; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hy), counitAdjMonoidHom_of_ne_one hy]
private noncomputable def dualGradeIn (n : ℕ) :
    Module.Dual ℂ (hadjGrade n) →ₗ[ℂ] Module.Dual ℂ HAdj :=
  dualPairDS ∘ₗ DirectSum.lof ℂ ℕ (fun m ↦ Module.Dual ℂ (hadjGrade m)) n
private lemma dualGradeIn_eq_zero_of_ne {p i : ℕ} (φ : Module.Dual ℂ (hadjGrade p))
    (hi : i ≠ p) {u : HAdj} (hu : u ∈ hadjGrade i) : dualGradeIn p φ u = 0 := by
  rw [dualGradeIn, LinearMap.comp_apply, dualPairDS_of_mem_hadjGrade hu]
  change (DirectSum.lof ℂ ℕ (fun n ↦ Module.Dual ℂ (hadjGrade n)) p φ) i ⟨u, hu⟩ = 0
  rw [DirectSum.apply_eq_component ℂ, DirectSum.component.of,
    dite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim, LinearMap.zero_apply]
private noncomputable def mulGradeDS (p q : ℕ) :
    Module.Dual ℂ (hadjGrade p) →ₗ[ℂ] Module.Dual ℂ (hadjGrade q) →ₗ[ℂ] DS :=
  ((_root_.TensorProduct.mk ℂ (Module.Dual ℂ HAdj) (Module.Dual ℂ HAdj)).compr₂
    (DirectSum.lof ℂ ℕ (fun n ↦ Module.Dual ℂ (hadjGrade n)) (p + q) ∘ₗ
      (Coalgebra.comul (R := ℂ) ∘ₗ (hadjGrade (p + q)).subtype).dualMap ∘ₗ
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj)).compl₁₂ (dualGradeIn p) (dualGradeIn q)
private noncomputable def mulDS : DS →ₗ[ℂ] DS →ₗ[ℂ] DS :=
  DirectSum.toModule ℂ ℕ (DS →ₗ[ℂ] DS) fun p ↦ (DirectSum.toModule ℂ ℕ
    (Module.Dual ℂ (hadjGrade p) →ₗ[ℂ] DS) fun q ↦ (mulGradeDS p q).flip).flip
private lemma dualDistrib_comul_eq_zero_of_ne {p q n : ℕ} {φ₁ φ₂ : Module.Dual ℂ HAdj}
    (hφ₁ : ∀ i ≠ p, ∀ u ∈ hadjGrade i, φ₁ u = 0)
    (hφ₂ : ∀ j ≠ q, ∀ v ∈ hadjGrade j, φ₂ v = 0) (hn : n ≠ p + q) {a : HAdj}
    (ha : a ∈ hadjGrade n) :
    _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₁ ⊗ₜ[ℂ] φ₂) (Coalgebra.comul (R := ℂ) a) =
      0 := by
  classical
  have hcomul := Bialgebra.IsConnectedGraded.comul_mem_antidiagonal (R := ℂ) (ℬ := hadjGrade) ha
  rw [← LinearMap.mem_ker]
  let T := LinearMap.ker (_root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₁ ⊗ₜ[ℂ] φ₂))
  refine Finset.sum_induction _ (fun S ↦ S ≤ T)
    (fun A B hA hB ↦ Submodule.add_eq_sup A B ▸ sup_le hA hB) bot_le (fun ij hij ↦ ?_) hcomul
  rw [Finset.mem_antidiagonal] at hij; rintro _ ⟨t, rfl⟩; rw [LinearMap.mem_ker]
  induction t using _root_.TensorProduct.inductionOn with
  | tmul u v =>
    rw [_root_.TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
      _root_.TensorProduct.dualDistrib_apply]
    rcases (by omega : ij.1 ≠ p ∨ ij.2 ≠ q) with hi | hj
    · rw [hφ₁ ij.1 hi u.1 u.2, zero_mul]
    · rw [hφ₂ ij.2 hj v.1 v.2, mul_zero]
  | add _ _ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
private lemma dualPairDS_mulGradeDS (p q : ℕ)
    (φ : Module.Dual ℂ (hadjGrade p)) (ψ : Module.Dual ℂ (hadjGrade q)) (a : HAdj) :
    dualPairDS (mulGradeDS p q φ ψ) a =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualGradeIn p φ ⊗ₜ[ℂ] dualGradeIn q ψ)
        (Coalgebra.comul (R := ℂ) a) := by
  classical
  refine LinearMap.congr_fun (hadj_linearMap_ext (g := _root_.TensorProduct.dualDistrib ℂ
      HAdj HAdj (dualGradeIn p φ ⊗ₜ[ℂ] dualGradeIn q ψ) ∘ₗ Coalgebra.comul (R := ℂ))
    fun x ↦ ?_) a
  rw [LinearMap.comp_apply]
  by_cases hdeg : x.degree = p + q
  · have hx : HAdj.single x 1 ∈ hadjGrade (p + q) := hdeg ▸ single_mem_hadjGrade x
    rw [dualPairDS_of_mem_hadjGrade hx]
    change ((DirectSum.lof ℂ ℕ (fun n ↦ Module.Dual ℂ (hadjGrade n)) (p + q) _) (p + q))
        ⟨HAdj.single x 1, hx⟩ = _
    rw [DirectSum.lof_apply]; rfl
  · rw [dualPairDS_of_mem_hadjGrade (single_mem_hadjGrade x)]
    have hzero : mulGradeDS p q φ ψ x.degree = 0 := by
      change ((DirectSum.lof ℂ ℕ (fun n ↦ Module.Dual ℂ (hadjGrade n)) (p + q) _) x.degree) = 0
      rw [DirectSum.apply_eq_component ℂ, DirectSum.component.of]
      exact dite_eq_right_iff.mpr fun h ↦ (hdeg h.symm).elim
    rw [hzero, LinearMap.zero_apply]; symm
    exact dualDistrib_comul_eq_zero_of_ne (fun _ hi _ hu ↦ dualGradeIn_eq_zero_of_ne φ hi hu)
      (fun _ hj _ hv ↦ dualGradeIn_eq_zero_of_ne ψ hj hv) hdeg (single_mem_hadjGrade x)
private lemma dualPairDS_mulDS (u v : DS) (a : HAdj) :
    dualPairDS (mulDS u v) a =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPairDS u ⊗ₜ[ℂ] dualPairDS v)
        (Coalgebra.comul (R := ℂ) a) := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | of p φ =>
    induction v using DirectSum.induction_on with
    | zero => simp
    | of q ψ =>
      rw [← DirectSum.lof_eq_of ℂ, ← DirectSum.lof_eq_of ℂ, mulDS, DirectSum.toModule_lof,
        LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]
      exact dualPairDS_mulGradeDS p q φ ψ a
    | add _ _ hv₁ hv₂ =>
      simp only [map_add, _root_.TensorProduct.tmul_add, LinearMap.add_apply, hv₁, hv₂]
  | add _ _ hu₁ hu₂ =>
    simp only [map_add, LinearMap.add_apply, _root_.TensorProduct.add_tmul, hu₁, hu₂]
private lemma dualDistrib_comp_comul_assoc (φ₁ φ₂ φ₃ : Module.Dual ℂ HAdj) (a : HAdj) :
    _root_.TensorProduct.dualDistrib ℂ HAdj HAdj
        ((_root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₁ ⊗ₜ[ℂ] φ₂) ∘ₗ
          Coalgebra.comul (R := ℂ)) ⊗ₜ[ℂ] φ₃) (Coalgebra.comul (R := ℂ) a) =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj
        (φ₁ ⊗ₜ[ℂ] (_root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₂ ⊗ₜ[ℂ] φ₃) ∘ₗ
          Coalgebra.comul (R := ℂ))) (Coalgebra.comul (R := ℂ) a) := by
  let d₁ := _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₁ ⊗ₜ[ℂ] φ₂)
  let d₂ := _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (φ₂ ⊗ₜ[ℂ] φ₃)
  have hL : _root_.TensorProduct.dualDistrib ℂ HAdj HAdj
      ((d₁ ∘ₗ Coalgebra.comul (R := ℂ)) ⊗ₜ[ℂ] φ₃) =
      _root_.TensorProduct.dualDistrib ℂ (HAdj ⊗[ℂ] HAdj) HAdj (d₁ ⊗ₜ[ℂ] φ₃) ∘ₗ
        (Coalgebra.comul (R := ℂ)).rTensor HAdj :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [_root_.TensorProduct.dualDistrib_apply]
  have hR : _root_.TensorProduct.dualDistrib ℂ HAdj HAdj
      (φ₁ ⊗ₜ[ℂ] (d₂ ∘ₗ Coalgebra.comul (R := ℂ))) =
      _root_.TensorProduct.dualDistrib ℂ HAdj (HAdj ⊗[ℂ] HAdj) (φ₁ ⊗ₜ[ℂ] d₂) ∘ₗ
        (Coalgebra.comul (R := ℂ)).lTensor HAdj :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [_root_.TensorProduct.dualDistrib_apply]
  have hAssoc (z : (HAdj ⊗[ℂ] HAdj) ⊗[ℂ] HAdj) :
      _root_.TensorProduct.dualDistrib ℂ (HAdj ⊗[ℂ] HAdj) HAdj (d₁ ⊗ₜ[ℂ] φ₃) z =
      _root_.TensorProduct.dualDistrib ℂ HAdj (HAdj ⊗[ℂ] HAdj) (φ₁ ⊗ₜ[ℂ] d₂)
        ((_root_.TensorProduct.assoc ℂ HAdj HAdj HAdj) z) := by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul xy _ => induction xy using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp [d₁, d₂, _root_.TensorProduct.dualDistrib_apply, mul_assoc]
      | add _ _ hu hv => simp [_root_.TensorProduct.add_tmul, hu, hv]
    | add _ _ hu hv => simp [hu, hv]
  rw [hL, hR, LinearMap.comp_apply, LinearMap.comp_apply, hAssoc, Coalgebra.coassoc_apply]
private lemma dualDistrib_counit_left (ψ : Module.Dual ℂ HAdj) (a : HAdj) :
    _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (Coalgebra.counit (R := ℂ) ⊗ₜ[ℂ] ψ)
      (Coalgebra.comul (R := ℂ) a) = ψ a := by
  have h : _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (Coalgebra.counit (R := ℂ) ⊗ₜ[ℂ] ψ) =
      ψ ∘ₗ (_root_.TensorProduct.lid ℂ HAdj).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) (A := HAdj)).rTensor HAdj :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [_root_.TensorProduct.dualDistrib_apply]
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, one_smul]
private lemma dualDistrib_counit_right (ψ : Module.Dual ℂ HAdj) (a : HAdj) :
    _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (ψ ⊗ₜ[ℂ] Coalgebra.counit (R := ℂ))
      (Coalgebra.comul (R := ℂ) a) = ψ a := by
  have h : _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (ψ ⊗ₜ[ℂ] Coalgebra.counit (R := ℂ)) =
      ψ ∘ₗ (_root_.TensorProduct.rid ℂ HAdj).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) (A := HAdj)).lTensor HAdj :=
    _root_.TensorProduct.ext' fun _ _ ↦ by
      simp [_root_.TensorProduct.dualDistrib_apply, mul_comm]
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_tmul, one_smul]

/-- Graded dual space `ℋ_{adj}^* = ⨁_{n ≥ 0} ℋ_{adj, n}^*` (`main.tex` Eq. (4.1),
lines 3166–3169). -/
@[ext] structure HAdjDual : Type where
  /-- Underlying element of the external direct sum `⨁ n, Module.Dual ℂ (hadjGrade n)`. -/
  toDirectSum : ⨁ n : ℕ, Module.Dual ℂ (hadjGrade n)

/-- Canonical dual basis element `f_{\{M\}} ∈ HAdjDual` (`main.tex` line 3198), supported in
degree `x.degree` and dual to `HAdj.single x 1`. -/
noncomputable def dualBasis (x : AdjClass) : HAdjDual := ⟨dualBasisDS x⟩

/-- Convolution multiplication on `HAdjDual` dual to the coproduct of `HAdj`. -/
noncomputable def HAdjDual.mul (f g : HAdjDual) : HAdjDual := ⟨mulDS f.toDirectSum g.toDirectSum⟩
theorem HAdjDual.mul_assoc (f g h : HAdjDual) :
    HAdjDual.mul (HAdjDual.mul f g) h = HAdjDual.mul f (HAdjDual.mul g h) :=
  HAdjDual.ext <| dualPairDS_injective <| LinearMap.ext fun a ↦ by
    have hm (u v : DS) : dualPairDS (mulDS u v) =
        _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPairDS u ⊗ₜ[ℂ] dualPairDS v) ∘ₗ
          Coalgebra.comul (R := ℂ) := LinearMap.ext (dualPairDS_mulDS u v)
    change dualPairDS (mulDS (mulDS f.toDirectSum g.toDirectSum) h.toDirectSum) a =
      dualPairDS (mulDS f.toDirectSum (mulDS g.toDirectSum h.toDirectSum)) a
    rw [dualPairDS_mulDS, dualPairDS_mulDS, hm, hm]; exact dualDistrib_comp_comul_assoc _ _ _ a
theorem HAdjDual.one_mul (f : HAdjDual) : HAdjDual.mul (dualBasis 1) f = f :=
  HAdjDual.ext <| dualPairDS_injective <| LinearMap.ext fun a ↦ by
    change dualPairDS (mulDS (dualBasisDS 1) f.toDirectSum) a = dualPairDS f.toDirectSum a
    rw [dualPairDS_mulDS, dualPairDS_oneDS]; exact dualDistrib_counit_left _ a
theorem HAdjDual.mul_one (f : HAdjDual) : HAdjDual.mul f (dualBasis 1) = f :=
  HAdjDual.ext <| dualPairDS_injective <| LinearMap.ext fun a ↦ by
    change dualPairDS (mulDS f.toDirectSum (dualBasisDS 1)) a = dualPairDS f.toDirectSum a
    rw [dualPairDS_mulDS, dualPairDS_oneDS]; exact dualDistrib_counit_right _ a
theorem HAdjDual.smul_mul (c : ℂ) (f g : HAdjDual) :
    HAdjDual.mul ⟨c • f.toDirectSum⟩ g = ⟨c • (HAdjDual.mul f g).toDirectSum⟩ :=
  HAdjDual.ext <| by change mulDS (c • _) _ = c • mulDS _ _; simp
theorem HAdjDual.mul_smul (c : ℂ) (f g : HAdjDual) :
    HAdjDual.mul f ⟨c • g.toDirectSum⟩ = ⟨c • (HAdjDual.mul f g).toDirectSum⟩ :=
  HAdjDual.ext <| by change mulDS _ (c • _) = c • mulDS _ _; simp

/-- Unital associative ring structure on `HAdjDual` dual to the coalgebra of `HAdj`.
Because `HAdj` is not cocommutative, this multiplication is noncommutative
(`main.tex` lines 3181–3194). -/
noncomputable instance instRingHAdjDual : Ring HAdjDual :=
  { zero := ⟨0⟩, add := fun f g ↦ ⟨f.toDirectSum + g.toDirectSum⟩,
    neg := fun f ↦ ⟨-f.toDirectSum⟩, sub := fun f g ↦ ⟨f.toDirectSum - g.toDirectSum⟩,
    nsmul := fun n f ↦ ⟨n • f.toDirectSum⟩, zsmul := fun z f ↦ ⟨z • f.toDirectSum⟩,
    add_assoc := fun _ _ _ ↦ HAdjDual.ext (add_assoc _ _ _),
    zero_add := fun _ ↦ HAdjDual.ext (zero_add _), add_zero := fun _ ↦ HAdjDual.ext (add_zero _),
    nsmul_zero := fun _ ↦ HAdjDual.ext (zero_nsmul _),
    nsmul_succ := fun _ _ ↦ HAdjDual.ext (succ_nsmul _ _),
    add_comm := fun _ _ ↦ HAdjDual.ext (add_comm _ _),
    sub_eq_add_neg := fun _ _ ↦ HAdjDual.ext (sub_eq_add_neg _ _),
    zsmul_zero' := fun _ ↦ HAdjDual.ext (zero_zsmul _),
    zsmul_succ' := fun _ _ ↦ HAdjDual.ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ HAdjDual.ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ HAdjDual.ext (neg_add_cancel _), one := dualBasis 1,
    mul := HAdjDual.mul, npow := @npowRec HAdjDual ⟨dualBasis 1⟩ ⟨HAdjDual.mul⟩,
    natCast := fun n ↦ ⟨(n : ℂ) • (dualBasis 1).toDirectSum⟩,
    intCast := fun z ↦ ⟨(z : ℂ) • (dualBasis 1).toDirectSum⟩,
    natCast_zero := HAdjDual.ext (by change ((0 : ℕ) : ℂ) • _ = 0; simp),
    natCast_succ := fun n ↦ HAdjDual.ext (by
      change ((n + 1 : ℕ) : ℂ) • _ = _; push_cast; rw [add_smul, one_smul]; rfl),
    intCast_ofNat := fun n ↦ HAdjDual.ext (by change ((n : ℤ) : ℂ) • _ = (n : ℂ) • _; simp),
    intCast_negSucc := fun n ↦ HAdjDual.ext (by
      change ((Int.negSucc n : ℤ) : ℂ) • (dualBasis 1).toDirectSum =
        -(((n + 1 : ℕ) : ℂ) • (dualBasis 1).toDirectSum)
      exact eq_neg_of_add_eq_zero_left (by
        rw [← add_smul, Int.cast_negSucc, neg_add_cancel, zero_smul])),
    mul_assoc := HAdjDual.mul_assoc, one_mul := HAdjDual.one_mul, mul_one := HAdjDual.mul_one,
    zero_mul := fun _ ↦ HAdjDual.ext (by change mulDS 0 _ = 0; simp),
    mul_zero := fun _ ↦ HAdjDual.ext (by change mulDS _ 0 = 0; simp),
    left_distrib := fun _ _ _ ↦ HAdjDual.ext (by change mulDS _ (_ + _) = _; simp; rfl),
    right_distrib := fun _ _ _ ↦ HAdjDual.ext (by change mulDS (_ + _) _ = _; simp; rfl),
    npow_zero := fun _ ↦ rfl, npow_succ := fun _ _ ↦ rfl }
noncomputable instance instAlgebraHAdjDual : Algebra ℂ HAdjDual where
  smul c f := ⟨c • f.toDirectSum⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨c • (dualBasis 1).toDirectSum⟩, map_one' := HAdjDual.ext (one_smul _ _)
      map_mul' c₁ c₂ := by
        change ⟨(c₁ * c₂) • _⟩ = HAdjDual.mul ⟨c₁ • _⟩ ⟨c₂ • _⟩
        rw [HAdjDual.smul_mul, HAdjDual.mul_smul, HAdjDual.one_mul, mul_smul]
      map_zero' := HAdjDual.ext (zero_smul _ _), map_add' c₁ c₂ := HAdjDual.ext (add_smul _ _ _) }
  commutes' c f := by
    change HAdjDual.mul ⟨c • _⟩ f = HAdjDual.mul f ⟨c • _⟩
    rw [HAdjDual.smul_mul, HAdjDual.mul_smul, HAdjDual.one_mul, HAdjDual.mul_one]
  smul_def' c f := by
    change ⟨c • _⟩ = HAdjDual.mul ⟨c • _⟩ f; rw [HAdjDual.smul_mul, HAdjDual.one_mul]

/-- Canonical `ℂ`-linear equivalence `HAdjDual ≃ₗ[ℂ] ⨁ n : ℕ, Module.Dual ℂ (hadjGrade n)`. -/
@[expose] noncomputable def HAdjDual.linearEquivDirectSum :
    HAdjDual ≃ₗ[ℂ] ⨁ n : ℕ, Module.Dual ℂ (hadjGrade n) where
  toFun := HAdjDual.toDirectSum; invFun := HAdjDual.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem HAdjDual.linearEquivDirectSum_apply (f : HAdjDual) :
    HAdjDual.linearEquivDirectSum f = f.toDirectSum := rfl
@[simp] theorem HAdjDual.linearEquivDirectSum_symm_apply (v : ⨁ n, Module.Dual ℂ (hadjGrade n)) :
    HAdjDual.linearEquivDirectSum.symm v = ⟨v⟩ := rfl
@[simp] theorem HAdjDual.toDirectSum_zero : (0 : HAdjDual).toDirectSum = 0 := by rfl
@[simp] theorem HAdjDual.toDirectSum_add (f g : HAdjDual) :
    (f + g).toDirectSum = f.toDirectSum + g.toDirectSum := by rfl
@[simp] theorem HAdjDual.toDirectSum_neg (f : HAdjDual) :
    (-f).toDirectSum = -f.toDirectSum := by rfl
@[simp] theorem HAdjDual.toDirectSum_sub (f g : HAdjDual) :
    (f - g).toDirectSum = f.toDirectSum - g.toDirectSum := by rfl
@[simp] theorem HAdjDual.toDirectSum_smul (c : ℂ) (f : HAdjDual) :
    (c • f).toDirectSum = c • f.toDirectSum := by rfl
@[simp] theorem HAdjDual.toDirectSum_sum {ι : Type*} (s : Finset ι) (F : ι → HAdjDual) :
    (∑ i ∈ s, F i).toDirectSum = ∑ i ∈ s, (F i).toDirectSum :=
  map_sum HAdjDual.linearEquivDirectSum F s

/-! ### Dual pairing `dualPair`, dual basis `dualBasis`, and coefficients -/

/-- Canonical `ℂ`-linear pairing embedding `HAdjDual →ₗ[ℂ] Module.Dual ℂ HAdj`. -/
noncomputable def dualPair : HAdjDual →ₗ[ℂ] Module.Dual ℂ HAdj :=
  dualPairDS ∘ₗ HAdjDual.linearEquivDirectSum.toLinearMap
theorem dualPair_of_mem_hadjGrade {n : ℕ} {a : HAdj} (ha : a ∈ hadjGrade n) (f : HAdjDual) :
    dualPair f a = f.toDirectSum n ⟨a, ha⟩ := dualPairDS_of_mem_hadjGrade ha f.toDirectSum
theorem dualPair_apply (f : HAdjDual) (a : HAdj) [∀ n (v : hadjGrade n), Decidable (v ≠ 0)] :
    dualPair f a = ∑ n ∈ (DirectSum.decompose hadjGrade a).support,
        f.toDirectSum n (DirectSum.decompose hadjGrade a n) := by
  conv_lhs => rw [← DirectSum.sum_support_decompose hadjGrade a, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦
    dualPair_of_mem_hadjGrade (DirectSum.decompose hadjGrade a n).2 f
theorem dualPair_injective : Function.Injective dualPair :=
  dualPairDS_injective.comp HAdjDual.linearEquivDirectSum.injective
theorem dualPair_ext {f g : HAdjDual} (h : ∀ a : HAdj, dualPair f a = dualPair g a) : f = g :=
  dualPair_injective (LinearMap.ext h)
theorem dualBasis_toDirectSum_self (x : AdjClass) {a : HAdj} (ha : a ∈ hadjGrade x.degree) :
    (dualBasis x).toDirectSum x.degree ⟨a, ha⟩ = a.coeff x := by
  change dualBasisDS x x.degree ⟨a, ha⟩ = _; rw [dualBasisDS_self]; rfl
theorem dualBasis_toDirectSum_ne (x : AdjClass) {m : ℕ} (hm : m ≠ x.degree) :
    (dualBasis x).toDirectSum m = 0 := dualBasisDS_ne x hm
theorem dualPair_dualBasis_apply (x : AdjClass) (a : HAdj) :
    dualPair (dualBasis x) a = a.coeff x := dualPairDS_dualBasisDS_apply x a
@[simp] theorem dualPair_dualBasis_single (x y : AdjClass) :
    dualPair (dualBasis x) (HAdj.single y 1) =
      @ite ℂ (x = y) (Classical.propDecidable _) 1 0 := by
  classical
  rw [dualPair_dualBasis_apply, HAdj.coeff_single, Finsupp.single_apply]
  by_cases h : x = y <;> simp [h, Ne.symm]

/-- Coefficient functional `f ↦ ⟨f, {x}⟩` on `HAdjDual`. -/
@[expose] noncomputable def HAdjDual.coeff (f : HAdjDual) (x : AdjClass) : ℂ :=
  dualPair f (HAdj.single x 1)
theorem HAdjDual.coeff_def (f : HAdjDual) (x : AdjClass) :
    f.coeff x = dualPair f (HAdj.single x 1) := rfl
@[simp] theorem HAdjDual.coeff_zero (x : AdjClass) : (0 : HAdjDual).coeff x = 0 := by
  simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_add (f g : HAdjDual) (x : AdjClass) :
    (f + g).coeff x = f.coeff x + g.coeff x := by simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_neg (f : HAdjDual) (x : AdjClass) :
    (-f).coeff x = -(f.coeff x) := by simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_sub (f g : HAdjDual) (x : AdjClass) :
    (f - g).coeff x = f.coeff x - g.coeff x := by simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_smul (c : ℂ) (f : HAdjDual) (x : AdjClass) :
    (c • f).coeff x = c * f.coeff x := by simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_sum {ι : Type*} (s : Finset ι) (F : ι → HAdjDual) (x : AdjClass) :
    (∑ i ∈ s, F i).coeff x = ∑ i ∈ s, (F i).coeff x := by simp [HAdjDual.coeff_def]
@[simp] theorem HAdjDual.coeff_dualBasis (x y : AdjClass) :
    (dualBasis x).coeff y = @ite ℂ (x = y) (Classical.propDecidable _) 1 0 := by
  rw [HAdjDual.coeff_def, dualPair_dualBasis_single]

theorem HAdjDual.coeff_eq_zero_of_finite (f : HAdjDual) :
    {x : AdjClass | f.coeff x ≠ 0}.Finite := by
  classical
  have hsub : {x : AdjClass | f.coeff x ≠ 0} ⊆
      ⋃ n ∈ f.toDirectSum.support, {x : AdjClass | x.degree = n} := fun x hx ↦ by
    rw [Set.mem_iUnion₂]; refine ⟨x.degree, ?_, rfl⟩; by_contra hn
    exact hx (by rw [HAdjDual.coeff_def, dualPair_of_mem_hadjGrade (single_mem_hadjGrade x) f,
      DFinsupp.notMem_support_iff.mp hn, LinearMap.zero_apply])
  exact Set.Finite.subset (f.toDirectSum.support.finite_toSet.biUnion fun n _ ↦
    Set.finite_coe_iff.mp (AdjClass.instFiniteDegreeSlice n)) hsub

private noncomputable def dualEvalLinear (x : AdjClass) : Module.Dual ℂ HAdjDual :=
  { toFun := fun f ↦ f.coeff x, map_add' := fun f g ↦ HAdjDual.coeff_add f g x,
    map_smul' := fun c f ↦ HAdjDual.coeff_smul c f x }
private lemma hadjDualBases : Module.DualBases dualBasis dualEvalLinear :=
  { eval_same := fun x ↦ by simp [dualEvalLinear]
    eval_of_ne := fun x y hxy ↦ by simp [dualEvalLinear, hxy.symm]
    total := fun h ↦ dualPair_injective <| hadj_linearMap_ext fun x ↦ h x
    finite := HAdjDual.coeff_eq_zero_of_finite }

/-- Canonical `ℂ`-linear basis `{f_{\{M\}}}` of `HAdjDual` indexed by `AdjClass`. -/
noncomputable def hadjDualBasis : Module.Basis AdjClass ℂ HAdjDual := hadjDualBases.basis
@[simp] theorem hadjDualBasis_apply (x : AdjClass) : hadjDualBasis x = dualBasis x := by
  change hadjDualBases.basis x = dualBasis x; rw [Module.DualBases.coe_basis]
@[simp] theorem hadjDualBasis_repr_apply (f : HAdjDual) (x : AdjClass) :
    hadjDualBasis.repr f x = f.coeff x := by
  change hadjDualBases.basis.repr f x = f.coeff x; rw [Module.DualBases.basis_repr_apply]; rfl

/-- Canonical `ℂ`-linear isomorphism `HAdjDual ≃ₗ[ℂ] (AdjClass →₀ ℂ)`. -/
@[expose] noncomputable def HAdjDual.toCoeff : HAdjDual ≃ₗ[ℂ] (AdjClass →₀ ℂ) :=
  hadjDualBasis.repr
@[simp] theorem HAdjDual.toCoeff_apply (f : HAdjDual) (x : AdjClass) :
    HAdjDual.toCoeff f x = f.coeff x := hadjDualBasis_repr_apply f x

/-- Finite support of `f : HAdjDual` in the dual basis `{dualBasis x}`. -/
@[expose] noncomputable def HAdjDual.support (f : HAdjDual) : Finset AdjClass :=
  (HAdjDual.toCoeff f).support
theorem HAdjDual.support_def (f : HAdjDual) : f.support = (HAdjDual.toCoeff f).support := rfl
@[simp] theorem HAdjDual.mem_support_iff (f : HAdjDual) (x : AdjClass) :
    x ∈ f.support ↔ f.coeff x ≠ 0 := by
  rw [HAdjDual.support_def, Finsupp.mem_support_iff, HAdjDual.toCoeff_apply]
@[simp] theorem HAdjDual.support_dualBasis (x : AdjClass) : (dualBasis x).support = {x} := by
  classical
  ext y; rw [HAdjDual.mem_support_iff, HAdjDual.coeff_dualBasis, Finset.mem_singleton]
  by_cases hxy : x = y <;> simp [hxy, eq_comm]
theorem HAdjDual.ext_coeff {f g : HAdjDual} (h : ∀ x : AdjClass, f.coeff x = g.coeff x) :
    f = g := HAdjDual.toCoeff.injective (Finsupp.ext h)
theorem HAdjDual.sum_single (f : HAdjDual) :
    (∑ x ∈ f.support, f.coeff x • dualBasis x) = f := by
  have h := hadjDualBasis.linearCombination_repr f
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [HAdjDual.support_def, HAdjDual.toCoeff, hadjDualBasis_repr_apply,
    hadjDualBasis_apply] using h
theorem hadjDual_linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ₁ φ₂ : HAdjDual →ₗ[ℂ] M} (h : ∀ x : AdjClass, φ₁ (dualBasis x) = φ₂ (dualBasis x)) :
    φ₁ = φ₂ := hadjDualBasis.ext fun x ↦ by simpa [hadjDualBasis_apply] using h x

theorem dualPair_apply_eq_sum_hadj (f : HAdjDual) (a : HAdj) :
    dualPair f a = ∑ x ∈ a.support, a.coeff x * f.coeff x := by
  conv_lhs => rw [← HAdj.sum_single a, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, HAdjDual.coeff_def]
theorem dualPair_apply_eq_sum_hadjDual (f : HAdjDual) (a : HAdj) :
    dualPair f a = ∑ x ∈ f.support, f.coeff x * a.coeff x := by
  conv_lhs => rw [← HAdjDual.sum_single f, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [dualPair_dualBasis_apply]
theorem one_eq_dualBasis_one : (1 : HAdjDual) = dualBasis 1 := rfl
@[simp] theorem dualBasis_one : dualBasis (1 : AdjClass) = (1 : HAdjDual) :=
  one_eq_dualBasis_one.symm
@[simp] theorem HAdjDual.coeff_one (x : AdjClass) :
    (1 : HAdjDual).coeff x = @ite ℂ (1 = x) (Classical.propDecidable _) 1 0 := by
  rw [one_eq_dualBasis_one, HAdjDual.coeff_dualBasis]
noncomputable instance instNontrivialHAdjDual : Nontrivial HAdjDual :=
  ⟨⟨1, 0, fun h ↦ by
    classical
    have h1 := congrArg (·.coeff 1) h
    simp only [HAdjDual.coeff_one, ↓reduceIte, HAdjDual.coeff_zero] at h1; exact one_ne_zero h1⟩⟩
theorem dualPair_one (a : HAdj) : dualPair (1 : HAdjDual) a = Coalgebra.counit (R := ℂ) a := by
  rw [one_eq_dualBasis_one, dualPair, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    HAdjDual.linearEquivDirectSum_apply]; exact LinearMap.congr_fun dualPairDS_oneDS a
theorem dualPair_one_eq : dualPair (1 : HAdjDual) = Coalgebra.counit (R := ℂ) :=
  LinearMap.ext dualPair_one
theorem dualPair_mul (f g : HAdjDual) (a : HAdj) :
    dualPair (f * g) a =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPair f ⊗ₜ[ℂ] dualPair g)
        (Coalgebra.comul (R := ℂ) a) :=
  dualPairDS_mulDS f.toDirectSum g.toDirectSum a
theorem dualPair_mul_eq (f g : HAdjDual) :
    dualPair (f * g) =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPair f ⊗ₜ[ℂ] dualPair g) ∘ₗ
        Coalgebra.comul (R := ℂ) :=
  LinearMap.ext (dualPair_mul f g)

/-! ### Dual tensor and threefold tensor pairings -/

private lemma injective_of_basis_dual_eval {ι W V : Type*} [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ W) (e : ι → V) (Φ : W →ₗ[ℂ] Module.Dual ℂ V)
    (hΦ : ∀ i j, Φ (b i) (e j) = if i = j then 1 else 0) : Function.Injective Φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
  apply b.ext_elem; intro i; rw [map_zero, Finsupp.zero_apply]
  have hev : Φ w (e i) = b.repr w i := by
    conv_lhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, hΦ, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun p _ hp ↦ by simp [hp])
      (fun hnot ↦ by simp [Finsupp.notMem_support_iff.mp hnot])]; simp
  rw [← hev, LinearMap.mem_ker.mp hw, LinearMap.zero_apply]

/-- Canonical `ℂ`-linear embedding
`HAdjDual ⊗[ℂ] HAdjDual →ₗ[ℂ] Module.Dual ℂ (HAdj ⊗[ℂ] HAdj)`. -/
@[expose] noncomputable def dualPairTensor :
    HAdjDual ⊗[ℂ] HAdjDual →ₗ[ℂ] Module.Dual ℂ (HAdj ⊗[ℂ] HAdj) :=
  _root_.TensorProduct.dualDistrib ℂ HAdj HAdj ∘ₗ _root_.TensorProduct.map dualPair dualPair
theorem dualPairTensor_def :
    dualPairTensor = _root_.TensorProduct.dualDistrib ℂ HAdj HAdj ∘ₗ
      _root_.TensorProduct.map dualPair dualPair := rfl
theorem dualPairTensor_tmul (f g : HAdjDual) :
    dualPairTensor (f ⊗ₜ[ℂ] g) =
      _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPair f ⊗ₜ[ℂ] dualPair g) := by
  rw [dualPairTensor_def, LinearMap.comp_apply, _root_.TensorProduct.map_tmul]
@[simp] theorem dualPairTensor_tmul_apply (f g : HAdjDual) (a b : HAdj) :
    dualPairTensor (f ⊗ₜ[ℂ] g) (a ⊗ₜ[ℂ] b) = dualPair f a * dualPair g b := by
  rw [dualPairTensor_tmul, _root_.TensorProduct.dualDistrib_apply]
theorem dualPairTensor_injective : Function.Injective dualPairTensor := by
  classical
  refine injective_of_basis_dual_eval (hadjDualBasis.tensorProduct hadjDualBasis)
    (fun p ↦ HAdj.single p.1 1 ⊗ₜ[ℂ] HAdj.single p.2 1) dualPairTensor fun p q ↦ ?_
  simp only [Module.Basis.tensorProduct_apply', hadjDualBasis_apply, dualPairTensor_tmul_apply,
    dualPair_dualBasis_single]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]
theorem dualPairTensor_ext {u v : HAdjDual ⊗[ℂ] HAdjDual}
    (h : ∀ a b : HAdj, dualPairTensor u (a ⊗ₜ[ℂ] b) = dualPairTensor v (a ⊗ₜ[ℂ] b)) : u = v :=
  dualPairTensor_injective <| LinearMap.ext fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Canonical `ℂ`-linear embedding
`HAdjDual ⊗[ℂ] (HAdjDual ⊗[ℂ] HAdjDual) →ₗ[ℂ]
  Module.Dual ℂ (HAdj ⊗[ℂ] (HAdj ⊗[ℂ] HAdj))`. -/
@[expose] noncomputable def dualPairTriple :
    HAdjDual ⊗[ℂ] (HAdjDual ⊗[ℂ] HAdjDual) →ₗ[ℂ]
      Module.Dual ℂ (HAdj ⊗[ℂ] (HAdj ⊗[ℂ] HAdj)) :=
  _root_.TensorProduct.dualDistrib ℂ HAdj (HAdj ⊗[ℂ] HAdj) ∘ₗ
    _root_.TensorProduct.map dualPair dualPairTensor
theorem dualPairTriple_def :
    dualPairTriple = _root_.TensorProduct.dualDistrib ℂ HAdj (HAdj ⊗[ℂ] HAdj) ∘ₗ
      _root_.TensorProduct.map dualPair dualPairTensor := rfl
@[simp] theorem dualPairTriple_tmul_apply (f g h : HAdjDual) (a b c : HAdj) :
    dualPairTriple (f ⊗ₜ[ℂ] (g ⊗ₜ[ℂ] h)) (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
      dualPair f a * (dualPair g b * dualPair h c) := by
  rw [dualPairTriple_def, LinearMap.comp_apply, _root_.TensorProduct.map_tmul,
    _root_.TensorProduct.dualDistrib_apply, dualPairTensor_tmul_apply]
theorem dualPairTriple_injective : Function.Injective dualPairTriple := by
  classical
  refine injective_of_basis_dual_eval
    (hadjDualBasis.tensorProduct (hadjDualBasis.tensorProduct hadjDualBasis))
    (fun p ↦ HAdj.single p.1 1 ⊗ₜ[ℂ] (HAdj.single p.2.1 1 ⊗ₜ[ℂ] HAdj.single p.2.2 1))
    dualPairTriple fun p q ↦ ?_
  simp only [Module.Basis.tensorProduct_apply', hadjDualBasis_apply, dualPairTriple_tmul_apply,
    dualPair_dualBasis_single]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2.1 = q.2.1 <;>
    by_cases h3 : p.2.2 = q.2.2 <;> simp [Prod.ext_iff, h1, h2, h3]
theorem dualPairTriple_ext {u v : HAdjDual ⊗[ℂ] (HAdjDual ⊗[ℂ] HAdjDual)}
    (h : ∀ a b c : HAdj,
      dualPairTriple u (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = dualPairTriple v (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))) :
    u = v :=
  dualPairTriple_injective <| LinearMap.ext fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a bc => induction bc using _root_.TensorProduct.inductionOn with
      | tmul b c => exact h a b c
      | add _ _ hy₁ hy₂ => simp [_root_.TensorProduct.tmul_add, hy₁, hy₂]
    | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
theorem coeff_mul (f g : HAdjDual) (x : AdjClass) :
    (f * g).coeff x =
      dualPairTensor (f ⊗ₜ[ℂ] g) (Coalgebra.comul (R := ℂ) (HAdj.single x 1)) := by
  rw [HAdjDual.coeff_def, dualPair_mul, dualPairTensor_tmul]
theorem coeff_mul_ofSymMat {V : Type*} [Fintype V] [DecidableEq V]
    (f g : HAdjDual) (M : SymMat V) (hM : M.NoIsolated) :
    (f * g).coeff (AdjClass.ofSymMat M hM) =
      ∑ P ∈ M.admFinset.attach,
        f.coeff (M.admBlocksClass P.1 (SymMat.mem_admFinset_iff.mp P.2)) *
          g.coeff (M.admQuotClass P.1) := by
  rw [coeff_mul, hadj_comul_def, AlgHom.toLinearMap_apply, comulAdjAlgHom_single, one_smul,
    comulAdjMonoidHom_ofSymMat, SymMat.comulSum_def, map_sum]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [dualPairTensor_tmul_apply, HAdjDual.coeff_def, HAdjDual.coeff_def]

/-! ### Counit, `AdjClass.factorPairs`, comultiplication, and cocommutative bialgebra -/

/-- Counit `ℂ`-algebra homomorphism `HAdjDual →ₐ[ℂ] ℂ`, sending `f ↦ ⟨f, 1⟩ = f.coeff 1`. -/
noncomputable def counitDualAlgHom : HAdjDual →ₐ[ℂ] ℂ where
  toFun f := dualPair f (1 : HAdj)
  map_one' := by rw [dualPair_one, Bialgebra.counit_one]
  map_mul' f g := by
    rw [dualPair_mul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.dualDistrib_apply]
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, dualPair_one,
      Bialgebra.counit_one, smul_eq_mul, mul_one, Algebra.algebraMap_self_apply]
theorem counitDualAlgHom_apply (f : HAdjDual) :
    counitDualAlgHom f = dualPair f (1 : HAdj) := by rfl
theorem counitDualAlgHom_one : counitDualAlgHom (1 : HAdjDual) = 1 := counitDualAlgHom.map_one
theorem counitDualAlgHom_mul (f g : HAdjDual) :
    counitDualAlgHom (f * g) = counitDualAlgHom f * counitDualAlgHom g :=
  counitDualAlgHom.map_mul f g
@[simp] theorem counitDualAlgHom_dualBasis (x : AdjClass) :
    counitDualAlgHom (dualBasis x) = @ite ℂ (x = 1) (Classical.propDecidable _) 1 0 := by
  classical
  rw [counitDualAlgHom_apply, ← HAdj.single_one_one, dualPair_dualBasis_single]
private lemma finite_degLe (N : ℕ) : {x : AdjClass | x.degree ≤ N}.Finite := by
  have hsub : {x : AdjClass | x.degree ≤ N} ⊆
      ⋃ n ∈ Finset.range (N + 1), {x : AdjClass | x.degree = n} := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨x.degree, Finset.mem_range.mpr (Nat.lt_succ_of_le hx), rfl⟩
  exact Set.Finite.subset ((Finset.range (N + 1)).finite_toSet.biUnion fun n _ ↦
    Set.finite_coe_iff.mp (AdjClass.instFiniteDegreeSlice n)) hsub
/-- Canonical finite set of ordered factorization pairs `(a, b)` with `a * b = x` in
`AdjClass`. -/
noncomputable def AdjClass.factorPairs (x : AdjClass) : Finset (AdjClass × AdjClass) :=
  let s := (finite_degLe x.degree).toFinset
  @Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 * p.2 = x)
    (Classical.decPred _) (s ×ˢ s)
@[simp] theorem AdjClass.mem_factorPairs_iff {x : AdjClass} {p : AdjClass × AdjClass} :
    p ∈ x.factorPairs ↔ p.1 * p.2 = x := by
  classical
  rw [AdjClass.factorPairs, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
    Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · exact ((AdjClass.degree_mul p.1 p.2).symm.trans (congrArg AdjClass.degree h)) ▸
      Nat.le_add_right _ _
  · exact ((AdjClass.degree_mul p.1 p.2).symm.trans (congrArg AdjClass.degree h)) ▸
      Nat.le_add_left _ _
theorem AdjClass.one_fst_mem_factorPairs (x : AdjClass) : (1, x) ∈ x.factorPairs :=
  AdjClass.mem_factorPairs_iff.mpr (one_mul x)
theorem AdjClass.one_snd_mem_factorPairs (x : AdjClass) : (x, 1) ∈ x.factorPairs :=
  AdjClass.mem_factorPairs_iff.mpr (mul_one x)
@[simp] theorem AdjClass.factorPairs_one : (1 : AdjClass).factorPairs = {(1, 1)} := by
  classical
  ext ⟨a, b⟩; rw [AdjClass.mem_factorPairs_iff, Finset.mem_singleton, Prod.ext_iff]
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ one_mul 1⟩
  have hd := congrArg AdjClass.degree hab; rw [AdjClass.degree_mul, AdjClass.degree_one] at hd
  exact ⟨AdjClass.degree_eq_zero_iff.mp (by omega), AdjClass.degree_eq_zero_iff.mp (by omega)⟩

/-- Linear comultiplication `HAdjDual →ₗ[ℂ] HAdjDual ⊗[ℂ] HAdjDual` dual to multiplication on
`HAdj`, sending `dualBasis x ↦ ∑ (a, b) ∈ x.factorPairs, dualBasis a ⊗ₜ[ℂ] dualBasis b`. -/
noncomputable def comulDualHom : HAdjDual →ₗ[ℂ] HAdjDual ⊗[ℂ] HAdjDual :=
  hadjDualBasis.constr ℂ fun x ↦ ∑ p ∈ x.factorPairs, dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2
@[simp] theorem comulDualHom_dualBasis (x : AdjClass) :
    comulDualHom (dualBasis x) = ∑ p ∈ x.factorPairs, dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2 := by
  rw [← hadjDualBasis_apply x, comulDualHom, Module.Basis.constr_basis]
private lemma dualPairTensor_comulDualHom (f : HAdjDual) (a b : HAdj) :
    dualPairTensor (comulDualHom f) (a ⊗ₜ[ℂ] b) = dualPair f (a * b) := by
  classical
  have h1 (x y z : AdjClass) :
      dualPairTensor (comulDualHom (dualBasis x)) (HAdj.single y 1 ⊗ₜ[ℂ] HAdj.single z 1) =
        dualPair (dualBasis x) (HAdj.single y 1 * HAdj.single z 1) := by
    rw [comulDualHom_dualBasis, map_sum, LinearMap.sum_apply, HAdj.single_mul_single, one_mul,
      dualPair_dualBasis_single]; simp only [dualPairTensor_tmul_apply, dualPair_dualBasis_single]
    by_cases hmem : (y, z) ∈ x.factorPairs
    · rw [Finset.sum_eq_single (y, z) (fun p _ hp ↦ by
        by_cases h1 : p.1 = y
        · have h2 : p.2 ≠ z := fun h2 ↦ hp (Prod.ext h1 h2); simp [h1, h2]
        · simp [h1]) (fun h ↦ (h hmem).elim)]; simp [AdjClass.mem_factorPairs_iff.mp hmem]
    · have hne : x ≠ y * z := fun heq ↦ hmem (AdjClass.mem_factorPairs_iff.mpr heq.symm)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_; by_cases h1 : p.1 = y
      · have h2 : p.2 ≠ z := fun h2 ↦ hmem (by rwa [← h1, ← h2]); simp [h1, h2]
      · simp [h1]
  refine LinearMap.congr_fun (hadjDual_linearMap_ext
    (φ₁ := (LinearMap.applyₗ (a ⊗ₜ[ℂ] b)).comp (dualPairTensor.comp comulDualHom))
    (φ₂ := (LinearMap.applyₗ (a * b)).comp dualPair) fun x ↦
      LinearMap.congr_fun (hadj_linearMap_ext
        (f := (dualPairTensor (comulDualHom (dualBasis x))).comp
          ((_root_.TensorProduct.mk ℂ HAdj HAdj).flip b))
        (g := (dualPair (dualBasis x)).comp (LinearMap.mulRight ℂ b)) fun y ↦
          LinearMap.congr_fun (hadj_linearMap_ext
            (f := (dualPairTensor (comulDualHom (dualBasis x))).comp
              (_root_.TensorProduct.mk ℂ HAdj HAdj (HAdj.single y 1)))
            (g := (dualPair (dualBasis x)).comp (LinearMap.mulLeft ℂ (HAdj.single y 1)))
            (h1 x y)) b) a) f
private lemma dualPairTensor_mul_apply (u v : HAdjDual ⊗[ℂ] HAdjDual) (a b : HAdj) :
    let 𝓡a := Coalgebra.Repr.arbitrary ℂ a; let 𝓡b := Coalgebra.Repr.arbitrary ℂ b
    dualPairTensor (u * v) (a ⊗ₜ[ℂ] b) = ∑ i ∈ 𝓡a.index, ∑ j ∈ 𝓡b.index,
      dualPairTensor u (𝓡a.left i ⊗ₜ[ℂ] 𝓡b.left j) *
        dualPairTensor v (𝓡a.right i ⊗ₜ[ℂ] 𝓡b.right j) := by
  intro 𝓡a 𝓡b; induction u using _root_.TensorProduct.inductionOn with
  | tmul f₁ f₂ => induction v using _root_.TensorProduct.inductionOn with
    | tmul g₁ g₂ =>
      have hdd (φ ψ : HAdjDual) {c : HAdj} {ι : Type} (𝓡c : Coalgebra.Repr ℂ c ι) :
          _root_.TensorProduct.dualDistrib ℂ HAdj HAdj (dualPair φ ⊗ₜ[ℂ] dualPair ψ)
            (Coalgebra.comul (R := ℂ) c) =
            ∑ k ∈ 𝓡c.index, dualPair φ (𝓡c.left k) * dualPair ψ (𝓡c.right k) := by
        rw [← 𝓡c.eq, map_sum]; simp [_root_.TensorProduct.dualDistrib_apply]
      rw [Algebra.TensorProduct.tmul_mul_tmul, dualPairTensor_tmul_apply, dualPair_mul,
        dualPair_mul, hdd f₁ g₁ 𝓡a, hdd f₂ g₂ 𝓡b, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [dualPairTensor_tmul_apply]; ring
    | add _ _ hv₁ hv₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, hv₁, hv₂, Finset.sum_add_distrib]
  | add _ _ hu₁ hu₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, hu₁, hu₂, Finset.sum_add_distrib]

/-- Comultiplication `ℂ`-algebra homomorphism
`comulDualAlgHom : HAdjDual →ₐ[ℂ] HAdjDual ⊗[ℂ] HAdjDual` dual to multiplication on `HAdj`
(`main.tex` lines 3171–3180). -/
noncomputable def comulDualAlgHom : HAdjDual →ₐ[ℂ] HAdjDual ⊗[ℂ] HAdjDual where
  toFun := comulDualHom
  map_one' := by
    rw [one_eq_dualBasis_one, comulDualHom_dualBasis, AdjClass.factorPairs_one,
      Finset.sum_singleton, dualBasis_one, Algebra.TensorProduct.one_def]
  map_mul' f g := dualPairTensor_ext fun a b ↦ by
    rw [dualPairTensor_comulDualHom, dualPair_mul, Bialgebra.comul_mul]
    let 𝓡a := Coalgebra.Repr.arbitrary ℂ a; let 𝓡b := Coalgebra.Repr.arbitrary ℂ b
    have hmul : Coalgebra.comul (R := ℂ) a * Coalgebra.comul (R := ℂ) b =
        ∑ i ∈ 𝓡a.index, ∑ j ∈ 𝓡b.index,
          (𝓡a.left i * 𝓡b.left j) ⊗ₜ[ℂ] (𝓡a.right i * 𝓡b.right j) := by
      conv_lhs => rw [← 𝓡a.eq, ← 𝓡b.eq, Finset.sum_mul_sum]
      simp_rw [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul, map_sum, dualPairTensor_mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [_root_.TensorProduct.dualDistrib_apply, dualPairTensor_comulDualHom,
        dualPairTensor_comulDualHom]
  map_zero' := comulDualHom.map_zero; map_add' := comulDualHom.map_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, one_eq_dualBasis_one, comulDualHom_dualBasis,
      AdjClass.factorPairs_one, Finset.sum_singleton, dualBasis_one,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
@[simp] theorem comulDualAlgHom_toLinearMap : comulDualAlgHom.toLinearMap = comulDualHom := by rfl
@[simp] theorem comulDualAlgHom_dualBasis (x : AdjClass) :
    comulDualAlgHom (dualBasis x) = ∑ p ∈ x.factorPairs, dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2 :=
  comulDualHom_dualBasis x
theorem comulDualAlgHom_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ HAdjDual HAdjDual HAdjDual).toAlgHom.comp
        ((Algebra.TensorProduct.map comulDualAlgHom (.id ℂ HAdjDual)).comp comulDualAlgHom) =
      (Algebra.TensorProduct.map (.id ℂ HAdjDual) comulDualAlgHom).comp comulDualAlgHom := by
  refine AlgHom.ext fun f ↦ dualPairTriple_ext fun a b c ↦ ?_
  change dualPairTriple ((_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual)
      ((_root_.TensorProduct.map comulDualHom LinearMap.id) (comulDualHom f)))
      (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
    dualPairTriple ((_root_.TensorProduct.map LinearMap.id comulDualHom) (comulDualHom f))
      (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c))
  have ha (u : HAdjDual ⊗[ℂ] HAdjDual) (v : HAdjDual) :
      dualPairTriple ((_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual) (u ⊗ₜ[ℂ] v))
        (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = dualPairTensor u (a ⊗ₜ[ℂ] b) * dualPair v c := by
    induction u using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [mul_assoc]
    | add _ _ hu₁ hu₂ => simp [_root_.TensorProduct.add_tmul, hu₁, hu₂, add_mul]
  have hL (w : HAdjDual ⊗[ℂ] HAdjDual) :
      dualPairTriple ((_root_.TensorProduct.assoc ℂ HAdjDual HAdjDual HAdjDual)
        ((_root_.TensorProduct.map comulDualHom LinearMap.id) w)) (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) =
        dualPairTensor w ((a * b) ⊗ₜ[ℂ] c) := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [ha, dualPairTensor_comulDualHom]
    | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  have hR (w : HAdjDual ⊗[ℂ] HAdjDual) :
      dualPairTriple ((_root_.TensorProduct.map LinearMap.id comulDualHom) w)
        (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = dualPairTensor w (a ⊗ₜ[ℂ] (b * c)) := by
    induction w using _root_.TensorProduct.inductionOn with
    | tmul _ _ => simp [dualPairTriple_def, _root_.TensorProduct.dualDistrib_apply,
        dualPairTensor_comulDualHom]
    | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  rw [hL, hR, dualPairTensor_comulDualHom, dualPairTensor_comulDualHom, mul_assoc]
theorem comulDualAlgHom_rTensor_counit :
    (Algebra.TensorProduct.map counitDualAlgHom (.id ℂ HAdjDual)).comp comulDualAlgHom =
      (Algebra.TensorProduct.lid ℂ HAdjDual).symm := by
  classical
  refine AlgHom.toLinearMap_injective <| hadjDual_linearMap_ext fun x ↦ ?_
  change (_root_.TensorProduct.map counitDualAlgHom.toLinearMap LinearMap.id)
      (comulDualHom (dualBasis x)) = (1 : ℂ) ⊗ₜ[ℂ] dualBasis x
  rw [comulDualHom_dualBasis, map_sum, Finset.sum_eq_single (1, x)]
  · simp
  · intro p hp hne
    have hp1 : p.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by
      have hm := AdjClass.mem_factorPairs_iff.mp hp; rwa [h1, one_mul] at hm))
    simp [counitDualAlgHom_dualBasis, hp1]
  · exact fun hnot ↦ (hnot (AdjClass.one_fst_mem_factorPairs x)).elim
theorem comulDualAlgHom_lTensor_counit :
    (Algebra.TensorProduct.map (.id ℂ HAdjDual) counitDualAlgHom).comp comulDualAlgHom =
      (Algebra.TensorProduct.rid ℂ ℂ HAdjDual).symm := by
  classical
  refine AlgHom.toLinearMap_injective <| hadjDual_linearMap_ext fun x ↦ ?_
  change (_root_.TensorProduct.map LinearMap.id counitDualAlgHom.toLinearMap)
      (comulDualHom (dualBasis x)) = dualBasis x ⊗ₜ[ℂ] (1 : ℂ)
  rw [comulDualHom_dualBasis, map_sum, Finset.sum_eq_single (x, 1)]
  · simp
  · intro p hp hne
    have hp2 : p.2 ≠ 1 := fun h2 ↦ hne (Prod.ext (by
      have hm := AdjClass.mem_factorPairs_iff.mp hp; rwa [h2, mul_one] at hm) h2)
    simp [counitDualAlgHom_dualBasis, hp2]
  · exact fun hnot ↦ (hnot (AdjClass.one_snd_mem_factorPairs x)).elim

/-- The `ℂ`-bialgebra structure on `HAdjDual` dual to `HAdj` (`main.tex` lines 3171–3193). -/
noncomputable instance instBialgebraHAdjDual : Bialgebra ℂ HAdjDual :=
  Bialgebra.ofAlgHom comulDualAlgHom counitDualAlgHom
    comulDualAlgHom_coassoc comulDualAlgHom_rTensor_counit comulDualAlgHom_lTensor_counit
theorem hadjDual_comul_def : Coalgebra.comul (R := ℂ) (A := HAdjDual) = comulDualHom := by rfl
theorem hadjDual_counit_def :
    Coalgebra.counit (R := ℂ) (A := HAdjDual) = counitDualAlgHom.toLinearMap := by rfl
theorem hadjDual_counit_apply (f : HAdjDual) : Coalgebra.counit (R := ℂ) f = f.coeff 1 := by
  rw [hadjDual_counit_def, AlgHom.toLinearMap_apply, counitDualAlgHom_apply, HAdj.one_def,
    HAdjDual.coeff_def]
@[simp] theorem hadjDual_counit_dualBasis (x : AdjClass) :
    Coalgebra.counit (R := ℂ) (dualBasis x) =
      @ite ℂ (x = 1) (Classical.propDecidable _) 1 0 :=
  counitDualAlgHom_dualBasis x
theorem dualPairTensor_comul (f : HAdjDual) (a b : HAdj) :
    dualPairTensor (Coalgebra.comul (R := ℂ) f) (a ⊗ₜ[ℂ] b) = dualPair f (a * b) :=
  dualPairTensor_comulDualHom f a b
theorem dualPairTensor_comul_eq (f : HAdjDual) :
    dualPairTensor (Coalgebra.comul (R := ℂ) f) = dualPair f ∘ₗ LinearMap.mul' ℂ HAdj :=
  LinearMap.ext fun z ↦ by
    induction z using _root_.TensorProduct.inductionOn with
    | tmul a b => exact dualPairTensor_comul f a b
    | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Cocommutativity of `HAdjDual`, dual to the commutativity of `HAdj` (`⊕`). -/
instance instIsCocommHAdjDual : Coalgebra.IsCocomm ℂ HAdjDual where
  comm_comp_comul := LinearMap.ext fun f ↦ dualPairTensor_ext fun a b ↦ by
    have hcomm (u : HAdjDual ⊗[ℂ] HAdjDual) :
        dualPairTensor ((_root_.TensorProduct.comm ℂ HAdjDual HAdjDual).toLinearMap u)
          (a ⊗ₜ[ℂ] b) = dualPairTensor u (b ⊗ₜ[ℂ] a) := by
      induction u using _root_.TensorProduct.inductionOn with
      | tmul _ _ => simp only [LinearEquiv.coe_toLinearMap, _root_.TensorProduct.comm_tmul,
          dualPairTensor_tmul_apply, mul_comm]
      | add _ _ hu₁ hu₂ =>
        rw [map_add, map_add, LinearMap.add_apply, hu₁, hu₂, map_add, LinearMap.add_apply]
    rw [LinearMap.comp_apply, hcomm, dualPairTensor_comul, dualPairTensor_comul, mul_comm]

/-! ### Connected `ℕ`-grading, Takeuchi `HopfAlgebra`, and antipode duality -/

/-- The degree-`n` homogeneous component `ℋ_{adj, n}^* = Span_ℂ { f_{\{M\}} | deg {M} = n }`
of `HAdjDual`. -/
noncomputable def hadjDualGrade (n : ℕ) : Submodule ℂ HAdjDual :=
  Submodule.span ℂ ((fun x : AdjClass ↦ dualBasis x) '' {x | x.degree = n})
theorem hadjDualGrade_def (n : ℕ) : hadjDualGrade n =
    Submodule.span ℂ ((fun x : AdjClass ↦ dualBasis x) '' {x | x.degree = n}) := by rfl
theorem mem_hadjDualGrade_iff {n : ℕ} {f : HAdjDual} :
    f ∈ hadjDualGrade n ↔ ∀ x ∈ f.support, x.degree = n := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · refine Submodule.span_induction (fun z hz x hx ↦ ?_)
      (fun x hx ↦ ((HAdjDual.mem_support_iff 0 x).mp hx (HAdjDual.coeff_zero x)).elim)
      (fun a b _ _ ha hb x hx ↦ ?_) (fun c a _ ha x hx ↦ ?_) hf
    · obtain ⟨w, hw, rfl⟩ := hz
      rw [HAdjDual.support_dualBasis, Finset.mem_singleton] at hx; exact hx ▸ hw
    · rw [HAdjDual.mem_support_iff, HAdjDual.coeff_add] at hx
      by_cases hxa : x ∈ a.support
      · exact ha x hxa
      · have ha0 : a.coeff x = 0 := not_not.mp (mt (HAdjDual.mem_support_iff a x).mpr hxa)
        exact hb x ((HAdjDual.mem_support_iff b x).mpr (by simpa [ha0] using hx))
    · rw [HAdjDual.mem_support_iff, HAdjDual.coeff_smul] at hx
      exact ha x ((HAdjDual.mem_support_iff a x).mpr (right_ne_zero_of_mul hx))
  · rw [← HAdjDual.sum_single f]
    exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hf x hx, rfl⟩)
theorem dualBasis_mem_hadjDualGrade (x : AdjClass) : dualBasis x ∈ hadjDualGrade x.degree :=
  Submodule.subset_span ⟨x, rfl, rfl⟩
theorem mem_hadjDualGrade_iff_toDirectSum {n : ℕ} {f : HAdjDual} :
    f ∈ hadjDualGrade n ↔ ∀ m : ℕ, m ≠ n → f.toDirectSum m = 0 := by
  rw [mem_hadjDualGrade_iff]; refine ⟨fun hf m hm ↦ ?_, fun hm x hx ↦ by_contra fun hxn ↦ ?_⟩
  · rw [← HAdjDual.sum_single f, HAdjDual.toDirectSum_sum, DirectSum.apply_eq_component ℂ,
      map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [← DirectSum.apply_eq_component ℂ, HAdjDual.toDirectSum_smul]
    change f.coeff x • (dualBasis x).toDirectSum m = 0
    rw [dualBasis_toDirectSum_ne x (hf x hx ▸ hm), smul_zero]
  · rw [HAdjDual.mem_support_iff, HAdjDual.coeff_def,
      dualPair_of_mem_hadjGrade (single_mem_hadjGrade x) f, hm x.degree hxn,
      LinearMap.zero_apply] at hx; exact hx rfl

/-- Each homogeneous component `hadjDualGrade n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalHAdjDualGrade (n : ℕ) : FiniteDimensional ℂ (hadjDualGrade n) := by
  let g : {x : AdjClass // x.degree = n} → hadjDualGrade n :=
    fun x ↦ ⟨dualBasis x.1, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
  have hspan : Submodule.span ℂ (Set.range g) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨f, hf⟩ _; have hf' := mem_hadjDualGrade_iff.mp hf
    have hfEq : (⟨f, hf⟩ : hadjDualGrade n) =
        ∑ x ∈ f.support.attach, f.coeff x.1 • g ⟨x.1, hf' x.1 x.2⟩ := by
      apply Subtype.ext; push_cast
      rw [Finset.sum_attach (s := f.support) (f := fun a ↦ f.coeff a • dualBasis a),
        HAdjDual.sum_single]
    rw [hfEq]
    exact sum_mem fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.1, hf' x.1 x.2⟩, rfl⟩)
  have hfin := Module.Finite.span_of_finite ℂ (Set.finite_range g)
  rw [hspan] at hfin; exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ))
instance instGradedMonoidHAdjDualGrade : SetLike.GradedMonoid hadjDualGrade where
  one_mem := mem_hadjDualGrade_iff.mpr fun x hx ↦ by
    rw [one_eq_dualBasis_one, HAdjDual.support_dualBasis, Finset.mem_singleton] at hx
    rw [hx, AdjClass.degree_one]
  mul_mem {p q f g} hf hg := by
    rw [mem_hadjDualGrade_iff]; intro x hx
    rw [HAdjDual.mem_support_iff, HAdjDual.coeff_def, dualPair_mul] at hx; by_contra hdeg
    refine hx (dualDistrib_comul_eq_zero_of_ne (p := p) (q := q)
      (fun i hi a ha ↦ ?_) (fun j hj b hb ↦ ?_) hdeg (single_mem_hadjGrade x))
    · rw [dualPair_of_mem_hadjGrade ha f, mem_hadjDualGrade_iff_toDirectSum.mp hf i hi,
        LinearMap.zero_apply]
    · rw [dualPair_of_mem_hadjGrade hb g, mem_hadjDualGrade_iff_toDirectSum.mp hg j hj,
        LinearMap.zero_apply]
private noncomputable def dualGradeProj (n : ℕ) :
    Module.Dual ℂ (hadjGrade n) →ₗ[ℂ] hadjDualGrade n where
  toFun φ := ⟨⟨DirectSum.lof ℂ ℕ (fun m ↦ Module.Dual ℂ (hadjGrade m)) n φ⟩,
    mem_hadjDualGrade_iff_toDirectSum.mpr fun m hm ↦ by
      change (DirectSum.lof ℂ ℕ (fun k ↦ Module.Dual ℂ (hadjGrade k)) n φ) m = 0
      rw [DirectSum.apply_eq_component ℂ, DirectSum.component.of,
        dite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim]⟩
  map_add' _ _ := Subtype.ext <| HAdjDual.ext <| by
    rw [Submodule.coe_add, HAdjDual.toDirectSum_add, ← map_add]
  map_smul' _ _ := Subtype.ext <| HAdjDual.ext <| by
    rw [RingHom.id_apply, SetLike.val_smul, HAdjDual.toDirectSum_smul, ← map_smul]
private noncomputable def hadjDualDecomposeLinear : HAdjDual →ₗ[ℂ] ⨁ n : ℕ, hadjDualGrade n :=
  DirectSum.toModule ℂ ℕ (⨁ n : ℕ, hadjDualGrade n)
    (fun n ↦ DirectSum.lof ℂ ℕ (fun m ↦ hadjDualGrade m) n ∘ₗ dualGradeProj n) ∘ₗ
      HAdjDual.linearEquivDirectSum.toLinearMap
private lemma hadjDualDecomposeLinear_of_mem {n : ℕ} {f : HAdjDual} (hf : f ∈ hadjDualGrade n) :
    hadjDualDecomposeLinear f = DirectSum.of (fun m ↦ hadjDualGrade m) n ⟨f, hf⟩ := by
  classical
  have hds : f.toDirectSum = DirectSum.lof ℂ ℕ (fun m ↦ Module.Dual ℂ (hadjGrade m)) n
      (f.toDirectSum n) := by
    apply DirectSum.ext_component ℂ; intro m
    rw [← DirectSum.apply_eq_component ℂ, ← DirectSum.apply_eq_component ℂ]
    simp only [DirectSum.apply_eq_component ℂ, DirectSum.component.of]
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [dite_eq_right_iff.mpr fun h ↦ (hmn h.symm).elim]
      exact (mem_hadjDualGrade_iff_toDirectSum.mp hf) m hmn
  rw [hadjDualDecomposeLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    HAdjDual.linearEquivDirectSum_apply, hds, DirectSum.toModule_lof, LinearMap.comp_apply,
    DirectSum.lof_eq_of]
  congr 1; exact Subtype.ext (HAdjDual.ext hds.symm)

/-- Direct-sum grading decomposition `HAdjDual →ₐ[ℂ] ⨁ n, hadjDualGrade n`. -/
noncomputable def hadjDualDecomposeAlgHom : HAdjDual →ₐ[ℂ] ⨁ n : ℕ, hadjDualGrade n where
  toFun := hadjDualDecomposeLinear
  map_one' := by rw [hadjDualDecomposeLinear_of_mem SetLike.GradedOne.one_mem]; rfl
  map_mul' f g := by
    let Φ := (LinearMap.mul ℂ HAdjDual).compr₂ hadjDualDecomposeLinear
    let Ψ := (LinearMap.mul ℂ (⨁ n : ℕ, hadjDualGrade n)).compl₁₂
      hadjDualDecomposeLinear hadjDualDecomposeLinear
    have hEq : Φ = Ψ := hadjDual_linearMap_ext fun x ↦ hadjDual_linearMap_ext fun y ↦ by
      change hadjDualDecomposeLinear (dualBasis x * dualBasis y) =
        hadjDualDecomposeLinear (dualBasis x) * hadjDualDecomposeLinear (dualBasis y)
      rw [hadjDualDecomposeLinear_of_mem (SetLike.GradedMul.mul_mem
          (dualBasis_mem_hadjDualGrade x) (dualBasis_mem_hadjDualGrade y)),
        hadjDualDecomposeLinear_of_mem (dualBasis_mem_hadjDualGrade x),
        hadjDualDecomposeLinear_of_mem (dualBasis_mem_hadjDualGrade y), DirectSum.of_mul_of]; rfl
    exact LinearMap.congr_fun (LinearMap.congr_fun hEq f) g
  map_zero' := hadjDualDecomposeLinear.map_zero
  map_add' := hadjDualDecomposeLinear.map_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hadjDualDecomposeLinear_of_mem
      SetLike.GradedOne.one_mem, Algebra.algebraMap_eq_smul_one]; rfl
theorem hadjDualDecomposeAlgHom_apply_of_mem {n : ℕ} {f : HAdjDual} (hf : f ∈ hadjDualGrade n) :
    hadjDualDecomposeAlgHom f = DirectSum.of (fun m ↦ hadjDualGrade m) n ⟨f, hf⟩ :=
  hadjDualDecomposeLinear_of_mem hf

/-- Graded `ℂ`-algebra structure on `HAdjDual` by edge degree `hadjDualGrade`. -/
noncomputable instance instGradedAlgebraHAdjDual : GradedAlgebra hadjDualGrade :=
  GradedAlgebra.ofAlgHom hadjDualGrade hadjDualDecomposeAlgHom
    (AlgHom.toLinearMap_injective <| hadjDual_linearMap_ext fun x ↦ by
      change DirectSum.coeAlgHom hadjDualGrade (hadjDualDecomposeAlgHom (dualBasis x)) =
        dualBasis x
      rw [hadjDualDecomposeAlgHom_apply_of_mem (dualBasis_mem_hadjDualGrade x),
        DirectSum.coeAlgHom_of])
    (fun _ v ↦ hadjDualDecomposeAlgHom_apply_of_mem v.2)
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
    (hx : x ∈ F i) : x ∈ ∑ j ∈ s, F j := sum_submodule_le_iff_finset.mp le_rfl i hi hx
private lemma hadjDual_comul_mem_antidiagonal {n : ℕ} {f : HAdjDual} (hf : f ∈ hadjDualGrade n) :
    Coalgebra.comul (R := ℂ) f ∈ ∑ ij ∈ Finset.antidiagonal n, LinearMap.range
        (_root_.TensorProduct.map (hadjDualGrade ij.1).subtype (hadjDualGrade ij.2).subtype) := by
  let F : ℕ × ℕ → Submodule ℂ (HAdjDual ⊗[ℂ] HAdjDual) := fun ij ↦
    LinearMap.range
      (_root_.TensorProduct.map (hadjDualGrade ij.1).subtype (hadjDualGrade ij.2).subtype)
  change Coalgebra.comul (R := ℂ) f ∈ ∑ ij ∈ Finset.antidiagonal n, F ij
  rw [mem_hadjDualGrade_iff] at hf; rw [← HAdjDual.sum_single f, map_sum]
  refine sum_mem fun x hx ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ (f.coeff x) ?_
  rw [hadjDual_comul_def, comulDualHom_dualBasis]; refine sum_mem fun p hp ↦ ?_
  have hpdeg : p.1.degree + p.2.degree = n := by
    rw [← AdjClass.degree_mul, AdjClass.mem_factorPairs_iff.mp hp, hf x hx]
  refine mem_sum_submodule_of_mem (s := Finset.antidiagonal n) (F := F)
    (i := (p.1.degree, p.2.degree)) (Finset.mem_antidiagonal.mpr hpdeg) ?_
  refine ⟨⟨dualBasis p.1, dualBasis_mem_hadjDualGrade p.1⟩ ⊗ₜ[ℂ]
    ⟨dualBasis p.2, dualBasis_mem_hadjDualGrade p.2⟩, ?_⟩
  rw [_root_.TensorProduct.map_tmul]; rfl

/-- `HAdjDual` graded by `hadjDualGrade` is a connected `ℕ`-graded `ℂ`-bialgebra. -/
instance instIsConnectedGradedHAdjDual : Bialgebra.IsConnectedGraded ℂ hadjDualGrade where
  grade_zero_le_range {f} hf := by
    classical
    rw [mem_hadjDualGrade_iff] at hf
    have hf1 : f = f.coeff 1 • (1 : HAdjDual) := HAdjDual.ext_coeff fun z ↦ by
      by_cases hz : z = 1
      · subst hz; simp
      · have hzsupp : z ∉ f.support := fun hm ↦ hz (AdjClass.degree_eq_zero_iff.mp (hf z hm))
        simp [not_not.mp (mt (HAdjDual.mem_support_iff f z).mpr hzsupp), Ne.symm hz]
    exact ⟨f.coeff 1, by rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← hf1]⟩
  counit_eq_zero_of_mem_pos {n} hn {f} hf := by
    classical
    rw [mem_hadjDualGrade_iff] at hf; rw [← HAdjDual.sum_single f, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxne : x ≠ 1 := fun h1 ↦ by
      have h0 : x.degree = 0 := h1 ▸ AdjClass.degree_one; have hdeg := hf x hx; omega
    simp only [map_smul, hadjDual_counit_dualBasis, hxne, ↓reduceIte, smul_zero]
  comul_mem_antidiagonal {_ _} hf := hadjDual_comul_mem_antidiagonal hf

/-- Takeuchi conilpotence of `HAdjDual`. -/
instance instTakeuchiConilpotentHAdjDual : Bialgebra.IsTakeuchiConilpotent ℂ HAdjDual :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent hadjDualGrade
/-- Canonical `HopfAlgebra ℂ HAdjDual` structure induced by the connected grading
`hadjDualGrade`. -/
noncomputable instance instHopfAlgebraHAdjDual : HopfAlgebra ℂ HAdjDual :=
  Bialgebra.hopfAlgebraOfConnectedGraded hadjDualGrade
private noncomputable def dualPairConvAlgHom : HAdjDual →ₐ[ℂ] WithConv (Module.Dual ℂ HAdj) where
  toFun f := WithConv.toConv (dualPair f)
  map_one' := WithConv.ext <| LinearMap.ext fun _ ↦ by
    rw [WithConv.ofConv_toConv, dualPair_one, LinearMap.convOne_apply,
      Algebra.algebraMap_self_apply]
  map_mul' f g := WithConv.ext <| LinearMap.ext fun _ ↦ by
    rw [WithConv.ofConv_toConv, dualPair_mul, LinearMap.convMul_apply]; rfl
  map_zero' := WithConv.ext (map_zero dualPair)
  map_add' f g := WithConv.ext (map_add dualPair f g)
  commutes' c := WithConv.ext <| LinearMap.ext fun _ ↦ by
    rw [WithConv.ofConv_toConv, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      dualPair_one, LinearMap.convAlgebraMap_apply, Algebra.algebraMap_self_apply]

/-- Antipode duality between `HAdjDual` and `HAdj`: `⟨S(f), a⟩ = ⟨f, S(a)⟩`. -/
theorem dualPair_antipode (f : HAdjDual) (a : HAdj) :
    dualPair (HopfAlgebra.antipode ℂ f) a = dualPair f (HopfAlgebra.antipode ℂ a) := by
  let ι : WithConv (HAdjDual →ₗ[ℂ] WithConv (Module.Dual ℂ HAdj)) :=
    WithConv.toConv dualPairConvAlgHom.toLinearMap
  let σ₁ : WithConv (HAdjDual →ₗ[ℂ] WithConv (Module.Dual ℂ HAdj)) :=
    WithConv.toConv (dualPairConvAlgHom.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ)
  let σ₂ : WithConv (HAdjDual →ₗ[ℂ] WithConv (Module.Dual ℂ HAdj)) :=
    WithConv.toConv ((WithConv.linearEquiv ℂ (Module.Dual ℂ HAdj)).symm.toLinearMap ∘ₗ
      (HopfAlgebra.antipode ℂ).dualMap ∘ₗ dualPair)
  have hleft : σ₁ * ι = 1 := WithConv.ext <| LinearMap.ext fun g ↦ by
    let 𝓡 := Coalgebra.Repr.arbitrary ℂ g; rw [𝓡.convMul_apply, LinearMap.convOne_apply]
    have hsum : ∑ i ∈ 𝓡.index, σ₁ (𝓡.left i) * ι (𝓡.right i) =
        dualPairConvAlgHom
          (∑ i ∈ 𝓡.index, HopfAlgebra.antipode ℂ (𝓡.left i) * 𝓡.right i) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (map_mul dualPairConvAlgHom _ _).symm
    rw [hsum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit 𝓡, dualPairConvAlgHom.commutes]
  have hright : ι * σ₂ = 1 := WithConv.ext <| LinearMap.ext fun g ↦ WithConv.ext <|
    LinearMap.ext fun b ↦ by
      let 𝓡 := Coalgebra.Repr.arbitrary ℂ g; let 𝒬 := Coalgebra.Repr.arbitrary ℂ b
      rw [𝓡.convMul_apply, LinearMap.convOne_apply, LinearMap.convAlgebraMap_apply,
        Algebra.algebraMap_self_apply, WithConv.ofConv_sum, LinearMap.sum_apply]
      have hterm : ∀ i ∈ 𝓡.index, (ι (𝓡.left i) * σ₂ (𝓡.right i)).ofConv b =
          ∑ j ∈ 𝒬.index, dualPairTensor (𝓡.left i ⊗ₜ[ℂ] 𝓡.right i)
            (𝒬.left j ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (𝒬.right j)) := fun i _ ↦ by
        rw [𝒬.convMul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [dualPairTensor_tmul_apply]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hswap : ∀ j ∈ 𝒬.index,
          (∑ i ∈ 𝓡.index, dualPairTensor (𝓡.left i ⊗ₜ[ℂ] 𝓡.right i)
            (𝒬.left j ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ (𝒬.right j))) =
            dualPair g (𝒬.left j * HopfAlgebra.antipode ℂ (𝒬.right j)) := fun j _ ↦ by
        rw [← LinearMap.sum_apply, ← map_sum, 𝓡.eq, dualPairTensor_comul]
      rw [Finset.sum_congr rfl hswap, ← map_sum,
        HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit 𝒬, Algebra.algebraMap_eq_smul_one,
        map_smul, HAdj.one_def, ← HAdjDual.coeff_def, ← hadjDual_counit_apply,
        smul_eq_mul, smul_eq_mul, mul_comm]
  have heq : σ₁ = σ₂ := left_inv_eq_right_inv hleft hright
  exact DFunLike.congr_fun
    (congrArg WithConv.ofConv (DFunLike.congr_fun (congrArg WithConv.ofConv heq) f)) a
theorem dualPair_antipode_eq (f : HAdjDual) :
    dualPair (HopfAlgebra.antipode ℂ f) = dualPair f ∘ₗ HopfAlgebra.antipode ℂ :=
  LinearMap.ext (dualPair_antipode f)
theorem HAdjDual.coeff_antipode (f : HAdjDual) (x : AdjClass) :
    (HopfAlgebra.antipode ℂ f).coeff x =
      dualPair f (HopfAlgebra.antipode ℂ (HAdj.single x 1)) := by
  rw [HAdjDual.coeff_def, dualPair_antipode]

/-! ### Proposition 4.1 (repaired Eq. (4.2)) and multiplicity-weighted subset formula -/

private lemma factorPairs_eq_insert [DecidableEq AdjClass] (x : AdjClass) :
    x.factorPairs = insert (x, 1) (insert (1, x)
      (@Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 ≠ 1 ∧ p.2 ≠ 1)
        (Classical.decPred _) x.factorPairs)) := by
  ext p
  simp only [Finset.mem_insert, @Finset.mem_filter _ _ (Classical.decPred _),
    AdjClass.mem_factorPairs_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · by_cases hp1 : p.1 = 1
    · right; left; exact Prod.ext hp1 (by rwa [hp1, one_mul] at hp)
    · by_cases hp2 : p.2 = 1
      · left; exact Prod.ext (by rwa [hp2, mul_one] at hp) hp2
      · right; right; exact ⟨hp, hp1, hp2⟩
  · rintro (rfl | rfl | ⟨hp, _, _⟩); exacts [mul_one x, one_mul x, hp]

/-- Repaired Proposition 4.1 (`main.tex` lines 3214–3228): exact coproduct of `dualBasis x`
summed over ordered factorizations `x.factorPairs` without multiplicity overcounting. -/
theorem prop_4_1_comul_dualBasis (x : AdjClass) :
    Coalgebra.comul (R := ℂ) (dualBasis x) =
      ∑ p ∈ x.factorPairs, dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2 := by
  rw [hadjDual_comul_def, comulDualHom_dualBasis]
/-- Repaired Equation (4.2) split for `x ≠ 1`: separates `dualBasis x ⊗ₜ 1 + 1 ⊗ₜ dualBasis x`
from nontrivial factorizations `(p.1 ≠ 1 ∧ p.2 ≠ 1)`. -/
theorem prop_4_1_comul_dualBasis_split {x : AdjClass} (hx : x ≠ 1) :
    Coalgebra.comul (R := ℂ) (dualBasis x) =
      dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x +
        ∑ p ∈ @Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 ≠ 1 ∧ p.2 ≠ 1)
            (Classical.decPred _) x.factorPairs,
          dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2 := by
  classical
  have hne : (x, (1 : AdjClass)) ≠ (1, x) := fun h ↦ hx (congrArg Prod.fst h)
  rw [prop_4_1_comul_dualBasis]; conv_lhs => rw [factorPairs_eq_insert x,
    Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), dualBasis_one]
  abel
private lemma toAdd_decompMulEquiv_prod {ι : Type*} (s : Finset ι) (c : ι → ConnClass) :
    Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i ∈ s, (c i).1)) =
      ∑ i ∈ s, Finsupp.single (c i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, map_mul, toAdd_mul, ih, (c i).2.decompMulEquiv_apply,
      toAdd_ofAdd, Finset.sum_insert hi]
private lemma prod_subset_fiber_card [DecidableEq ConnClass] {k : ℕ} (c : Fin k → ConnClass)
    (I : Finset (Fin k)) (a : ConnClass) :
    Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i ∈ I, (c i).1)) a =
      (I ∩ (Finset.univ : Finset (Fin k)).filter (fun i ↦ c i = a)).card := by
  rw [toAdd_decompMulEquiv_prod, Finset.sum_apply']
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]
  congr 1; ext i; simp [Finset.mem_inter, Finset.mem_filter, eq_comm]
private lemma card_subset_eq_of_factorPair [DecidableEq AdjClass] {k : ℕ}
    (c : Fin k → ConnClass) {p : AdjClass × AdjClass}
    (hp : p ∈ (∏ i : Fin k, (c i).1).factorPairs) :
    ((Finset.univ : Finset (Finset (Fin k))).filter fun I ↦
        (∏ i ∈ I, (c i).1, ∏ i ∈ Iᶜ, (c i).1) = p).card =
      ∏ a ∈ (Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i : Fin k, (c i).1))).support,
        (Multiplicative.toAdd (AdjClass.decompMulEquiv (∏ i : Fin k, (c i).1)) a).choose
          (Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) a) := by
  classical
  let x : AdjClass := ∏ i : Fin k, (c i).1
  let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  let μ₁ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv p.1)
  have hp_eq : p.1 * p.2 = x := AdjClass.mem_factorPairs_iff.mp hp
  let fiber (a : ConnClass) : Finset (Fin k) := Finset.univ.filter fun i ↦ c i = a
  have hμ_card (a : ConnClass) : μ a = (fiber a).card := by
    dsimp only [μ, x]; simpa [fiber] using prod_subset_fiber_card c Finset.univ a
  have hprod_eq_iff (I : Finset (Fin k)) : (∏ i ∈ I, (c i).1, ∏ i ∈ Iᶜ, (c i).1) = p ↔
      ∀ a ∈ μ.support, (I ∩ fiber a).card = μ₁ a := by
    have hfst : ∏ i ∈ I, (c i).1 = p.1 ↔ (∏ i ∈ I, (c i).1, ∏ i ∈ Iᶜ, (c i).1) = p := by
      refine ⟨fun h1 ↦ Prod.ext h1 ?_, fun h ↦ congrArg Prod.fst h⟩
      have hcomp := (Finset.prod_mul_prod_compl I fun i ↦ (c i).1).trans hp_eq.symm
      rw [h1] at hcomp
      have hadd := congrArg (fun z ↦ Multiplicative.toAdd (AdjClass.decompMulEquiv z)) hcomp
      simp only [map_mul, toAdd_mul] at hadd
      exact AdjClass.decompMulEquiv.injective (Multiplicative.toAdd.injective
        (add_left_cancel hadd))
    rw [← hfst]; refine ⟨fun h1 a _ ↦ by rw [← prod_subset_fiber_card c I a, h1], fun hcard ↦ ?_⟩
    apply AdjClass.decompMulEquiv.injective; apply Multiplicative.toAdd.injective
    ext a; rw [prod_subset_fiber_card c I a]
    by_cases ha : a ∈ μ.support
    · exact hcard a ha
    · have h0 : μ a = 0 := Finsupp.notMem_support_iff.mp ha
      have hfib : fiber a = ∅ := Finset.card_eq_zero.mp (hμ_card a ▸ h0)
      have hμ_le : μ₁ a ≤ μ a := by
        have hadd : μ₁ + Multiplicative.toAdd (AdjClass.decompMulEquiv p.2) = μ := by
          dsimp only [μ₁, μ, x]; rw [← toAdd_mul, ← map_mul, hp_eq]
        rw [← hadd]; exact Nat.le_add_right _ _
      have hμ₁0 : μ₁ a = 0 := Nat.le_zero.mp (h0 ▸ hμ_le)
      change (I ∩ fiber a).card = μ₁ a; rw [hfib, Finset.inter_empty, Finset.card_empty, hμ₁0]
  let Dom := {I : Finset (Fin k) // (∏ i ∈ I, (c i).1, ∏ i ∈ Iᶜ, (c i).1) = p}
  let Cod := Π a : μ.support, (fiber a.1).powersetCard (μ₁ a.1)
  have hinter (S : Cod) {b : ConnClass} (hb : b ∈ μ.support) :
      (Finset.univ.biUnion fun a : μ.support ↦ (S a).1) ∩ fiber b = (S ⟨b, hb⟩).1 := by
    ext i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, fiber]
    refine ⟨?_, fun hi ↦ ⟨⟨⟨b, hb⟩, hi⟩,
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (S ⟨b, hb⟩).2).1 hi)).2⟩⟩
    rintro ⟨⟨a, hiSa⟩, hcb⟩
    have hca : c i = a.1 :=
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (S a).2).1 hiSa)).2
    have haeq : a = ⟨b, hb⟩ := Subtype.ext (hca.symm.trans hcb)
    subst haeq; exact hiSa
  let eqv : Dom ≃ Cod :=
    { toFun := fun ⟨I, hI⟩ a ↦ ⟨I ∩ fiber a.1, Finset.mem_powersetCard.mpr
        ⟨Finset.inter_subset_right, (hprod_eq_iff I).mp hI a.1 a.2⟩⟩
      invFun := fun S ↦ ⟨Finset.univ.biUnion fun a : μ.support ↦ (S a).1, (hprod_eq_iff _).mpr
        fun b hb ↦ by rw [hinter S hb]; exact (Finset.mem_powersetCard.mp (S ⟨b, hb⟩).2).2⟩
      left_inv := fun ⟨I, _⟩ ↦ Subtype.ext <| by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_filter, fiber]
        refine ⟨fun ⟨_, hiI, _⟩ ↦ hiI, fun hiI ↦ ⟨⟨c i, Finsupp.mem_support_iff.mpr ?_⟩,
          hiI, rfl⟩⟩
        rw [hμ_card, ← Nat.pos_iff_ne_zero, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      right_inv := fun S ↦ funext fun ⟨b, hb⟩ ↦ Subtype.ext (hinter S hb) }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_pi]
  simp only [Fintype.card_coe, Finset.card_powersetCard]
  rw [Finset.prod_coe_sort μ.support fun a ↦ (fiber a).card.choose (μ₁ a)]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [hμ_card a]

/-- Multiplicity-weighted subset form of Proposition 4.1 (`main.tex` Eq. (4.2)): for any
connected family `c : Fin k → ConnClass` with product `x = ∏ i, (c i).1`, summing
`dualBasis (∏_{i ∈ I} c_i) ⊗ dualBasis (∏_{i ∈ Iᶜ} c_i)` over all subsets `I ⊆ [k]` yields
`Coalgebra.comul (dualBasis x)` with each pair `(p.1, p.2)` weighted by
`∏_{a ∈ supp μ} \binom{μ(a)}{μ₁(a)}`. -/
theorem prop_4_1_subset_sum_weighted {k : ℕ} (c : Fin k → ConnClass) :
    let x : AdjClass := ∏ i : Fin k, (c i).1
    let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
    ∑ I : Finset (Fin k),
        dualBasis (∏ i ∈ I, (c i).1) ⊗ₜ[ℂ] dualBasis (∏ i ∈ Iᶜ, (c i).1) =
      ∑ p ∈ x.factorPairs,
        (∏ a ∈ μ.support,
          (μ a).choose (Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) a)) •
            (dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2) := by
  classical
  intro x μ
  have hmaps : ∀ I ∈ (Finset.univ : Finset (Finset (Fin k))),
      (∏ i ∈ I, (c i).1, ∏ i ∈ Iᶜ, (c i).1) ∈ x.factorPairs := fun I _ ↦
    AdjClass.mem_factorPairs_iff.mpr (Finset.prod_mul_prod_compl I fun i ↦ (c i).1)
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps
    (fun p : AdjClass × AdjClass ↦ dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2)]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [Finset.sum_const, card_subset_eq_of_factorPair c hp]
/-- Proper-subset weighted form of Equation (4.2) for `1 ≤ k` (`x ≠ 1`): splits off the empty
and full subsets (`dualBasis x ⊗ₜ 1 + 1 ⊗ₜ dualBasis x`), leaving the proper nonempty subset
sum equal to the nontrivial factorization sum weighted by binomial multiplicities. -/
theorem prop_4_1_subset_sum_proper_weighted {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ConnClass) :
    let x : AdjClass := ∏ i : Fin k, (c i).1
    let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).filter
        (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin k))),
        dualBasis (∏ i ∈ I, (c i).1) ⊗ₜ[ℂ] dualBasis (∏ i ∈ Iᶜ, (c i).1) =
      ∑ p ∈ @Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 ≠ 1 ∧ p.2 ≠ 1)
          (Classical.decPred _) x.factorPairs,
        (∏ a ∈ μ.support,
          (μ a).choose (Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) a)) •
            (dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2) := by
  classical
  intro x μ
  have huniv_ne : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hx_ne : x ≠ 1 := fun hx1 ↦ by
    have hdeg := congrArg AdjClass.degree hx1
    rw [AdjClass.degree_one, AdjClass.degree_prod] at hdeg
    have hpos := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) ↦ (c i).2.degree_pos)
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩; omega
  have hcov : (Finset.univ : Finset (Finset (Fin k))) = insert Finset.univ (insert ∅
      ((Finset.univ : Finset (Finset (Fin k))).filter
        fun I ↦ I ≠ ∅ ∧ I ≠ Finset.univ)) := by
    ext I; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]; tauto
  have hfull := prop_4_1_subset_sum_weighted c; dsimp only at hfull
  have hne : (x, (1 : AdjClass)) ≠ (1, x) := fun h ↦ hx_ne (congrArg Prod.fst h)
  rw [hcov, Finset.sum_insert (by simp [huniv_ne]), Finset.sum_insert (by simp)] at hfull
  simp only [Finset.compl_univ, Finset.compl_empty, Finset.prod_empty, dualBasis_one] at hfull
  rw [factorPairs_eq_insert x, Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp),
    Finset.prod_eq_one (fun a _ ↦ Nat.choose_self (μ a))] at hfull
  simp only [map_one, toAdd_one, Finsupp.zero_apply, Nat.choose_zero_right,
    Finset.prod_const_one, one_nsmul, dualBasis_one] at hfull
  exact add_left_cancel (add_left_cancel hfull)

/-- When the connected components `c : Fin k → ConnClass` are pairwise distinct, every
multiplicity `μ(a)` equals `1` on `μ.support`, so Equation (4.2)'s subset sum agrees exactly
with `Coalgebra.comul (dualBasis (∏ i, (c i).1))`. -/
theorem prop_4_1_eq_4_2_of_injective {k : ℕ} {c : Fin k → ConnClass} (hc : Function.Injective c) :
    ∑ I : Finset (Fin k),
        dualBasis (∏ i ∈ I, (c i).1) ⊗ₜ[ℂ] dualBasis (∏ i ∈ Iᶜ, (c i).1) =
      Coalgebra.comul (R := ℂ) (dualBasis (∏ i : Fin k, (c i).1)) := by
  classical
  let x : AdjClass := ∏ i : Fin k, (c i).1
  let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  rw [prop_4_1_subset_sum_weighted c, prop_4_1_comul_dualBasis]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hle (a : ConnClass) : Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) a ≤ μ a := by
    have hadd : Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) +
        Multiplicative.toAdd (AdjClass.decompMulEquiv p.2) = μ := by
      rw [← toAdd_mul, ← map_mul, AdjClass.mem_factorPairs_iff.mp hp]
    rw [← hadd]; exact Nat.le_add_right _ _
  have hwt : (∏ a ∈ μ.support,
      (μ a).choose (Multiplicative.toAdd (AdjClass.decompMulEquiv p.1) a)) = 1 :=
    Finset.prod_eq_one fun a ha ↦ by
      have h1 : μ a = 1 := by
        dsimp only [μ, x] at ha ⊢
        rw [toAdd_decompMulEquiv_prod, Finsupp.mem_support_iff, Finset.sum_apply'] at ha
        rw [toAdd_decompMulEquiv_prod, Finset.sum_apply']
        simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id] at ha ⊢
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha)
        have hca : c i₀ = a := (Finset.mem_filter.mp hi₀).2
        rw [Finset.card_eq_one]
        exact ⟨i₀, by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, ← hca, hc.eq_iff]⟩
      have hle1 : _ ≤ 1 := h1 ▸ hle a
      rw [h1]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h0 <;> simp [h0]
  change (∏ a ∈ μ.support, _) • (dualBasis p.1 ⊗ₜ[ℂ] dualBasis p.2) = _; rw [hwt, one_nsmul]
/-- Explicit counterexample to the unweighted subset formula Equation (4.2) when connected
components repeat: for `x = c₀ * c₀` (`k = 2`, `c₀` connected), the proper-subset sum in
Eq. (4.2) has coefficient `2` on `dualBasis c₀ ⊗ₜ dualBasis c₀`, whereas the true reduced
coproduct has coefficient `1`. -/
theorem prop_4_1_repeated_ne_comul (c₀ : ConnClass) :
    let c : Fin 2 → ConnClass := fun _ ↦ c₀
    let x : AdjClass := ∏ i : Fin 2, (c i).1
    dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x +
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin 2))).filter
          (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin 2))),
        dualBasis (∏ i ∈ I, (c i).1) ⊗ₜ[ℂ] dualBasis (∏ i ∈ Iᶜ, (c i).1) ≠
      Coalgebra.comul (R := ℂ) (dualBasis x) := by
  classical
  intro c x hEq
  have hx : x = c₀.1 * c₀.1 := by simp [x, c, Fin.prod_univ_two]
  have hP : ((Finset.univ : Finset (Finset (Fin 2))).filter
      (fun I ↦ I ≠ ∅ ∧ I ≠ (Finset.univ : Finset (Fin 2)))) = {{0}, {1}} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]; refine ⟨fun ⟨hne, hnu⟩ ↦ ?_, ?_⟩
    · by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      · exact (hnu (Finset.eq_univ_iff_forall.mpr fun j ↦ by
          fin_cases j <;> assumption)).elim
      · left; ext j; fin_cases j <;> simp [h0, h1]
      · right; ext j; fin_cases j <;> simp [h0, h1]
      · exact (hne (Finset.eq_empty_iff_forall_notMem.mpr fun j ↦ by
          fin_cases j <;> simp [h0, h1])).elim
    · rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩ <;> simp [Finset.ext_iff]
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by ext j; fin_cases j <;> simp
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by ext j; fin_cases j <;> simp
  have heval := congrArg
    (fun t ↦ dualPairTensor t (HAdj.single c₀.1 1 ⊗ₜ[ℂ] HAdj.single c₀.1 1)) hEq
  rw [hP, Finset.sum_pair (fun h ↦ by simpa using Finset.ext_iff.mp h 0), hc0, hc1, map_add,
    map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply] at heval
  dsimp only [c] at heval
  simp only [Finset.prod_singleton, dualPairTensor_tmul_apply, one_eq_dualBasis_one,
    dualPair_dualBasis_single, c₀.2.ne_one.symm, ↓reduceIte, mul_zero, zero_mul, add_zero,
    zero_add, mul_one, dualPairTensor_comul, HAdj.single_mul_single, hx] at heval
  norm_num at heval

/-! ### Corollary 4.1 and Equation (4.3): primitive Lie subalgebra `P(ℋ_{adj}^*)` -/

private lemma exists_isConn_factor_of_ne_one {x : AdjClass} (hx : x ≠ 1) :
    ∃ (c₀ : ConnClass) (b : AdjClass), c₀.1 * b = x ∧
      1 ≤ Multiplicative.toAdd (AdjClass.decompMulEquiv x) c₀ ∧
      Multiplicative.toAdd (AdjClass.decompMulEquiv b) =
        Multiplicative.toAdd (AdjClass.decompMulEquiv x) - Finsupp.single c₀ 1 := by
  classical
  let μ : ConnClass →₀ ℕ := Multiplicative.toAdd (AdjClass.decompMulEquiv x)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hx <| AdjClass.decompMulEquiv.injective <|
    AdjClass.decompMulEquiv.map_one.symm ▸
      Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  obtain ⟨c₀, hc₀⟩ := Finsupp.support_nonempty_iff.mpr hμ_ne
  have hc₀_pos : 1 ≤ μ c₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc₀)
  let b : AdjClass :=
    AdjClass.decompMulEquiv.symm (Multiplicative.ofAdd (μ - Finsupp.single c₀ 1))
  refine ⟨c₀, b, ?_, hc₀_pos, by simp [b, μ]⟩
  apply AdjClass.decompMulEquiv.injective
  rw [map_mul, c₀.2.decompMulEquiv_apply, AdjClass.decompMulEquiv.apply_symm_apply, ← ofAdd_add]
  apply congrArg Multiplicative.ofAdd; ext d
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
  change (Finsupp.single c₀ 1) d + (μ d - (Finsupp.single c₀ 1) d) = μ d
  by_cases hd : c₀ = d
  · subst hd; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hd)]; omega
private lemma compCount_eq_zero_iff {x : AdjClass} : x.compCount = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ AdjClass.compCount_one⟩
  by_contra hx1; obtain ⟨c₀, b, hmul, _, _⟩ := exists_isConn_factor_of_ne_one hx1
  have hsum : x.compCount = 1 + b.compCount := by
    rw [← hmul, AdjClass.compCount_mul, c₀.2.compCount_eq_one]
  omega
private lemma isConn_iff_ne_one_and_factor_trivial {x : AdjClass} :
    x.IsConn ↔ x ≠ 1 ∧ ∀ a b : AdjClass, a * b = x → a = 1 ∨ b = 1 := by
  classical
  constructor
  · intro hx; refine ⟨hx.ne_one, fun a b hab ↦ ?_⟩
    have hcount : a.compCount + b.compCount = 1 := by
      rw [← AdjClass.compCount_mul, hab, hx.compCount_eq_one]
    by_cases ha : a.compCount = 0
    · left; exact compCount_eq_zero_iff.mp ha
    · right; exact compCount_eq_zero_iff.mp (by omega)
  · rintro ⟨hx1, hfac⟩
    obtain ⟨c₀, b, hmul, _, hb_eq⟩ := exists_isConn_factor_of_ne_one hx1
    rcases hfac c₀.1 b hmul with hc1 | hb1
    · exact (c₀.2.ne_one hc1).elim
    · have hb0 : Multiplicative.toAdd (AdjClass.decompMulEquiv x) - Finsupp.single c₀ 1 = 0 := by
        rw [← hb_eq, hb1, map_one, toAdd_one]
      have hμ_eq : Multiplicative.toAdd (AdjClass.decompMulEquiv x) = Finsupp.single c₀ 1 := by
        ext d; have hd := Finsupp.ext_iff.mp hb0 d
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.zero_apply] at hd
        by_cases hdc : c₀ = d
        · subst hdc; rw [Finsupp.single_eq_same] at hd ⊢; omega
        · rw [Finsupp.single_eq_of_ne (Ne.symm hdc)] at hd ⊢; simpa using hd
      have hx_eq : x = c₀.1 := AdjClass.decompMulEquiv.injective <|
        Multiplicative.toAdd.injective
          (hμ_eq.trans (by rw [c₀.2.decompMulEquiv_apply, toAdd_ofAdd]))
      exact hx_eq ▸ c₀.2
private lemma coeff_eq_zero_of_primitive_factor {f : HAdjDual}
    (hf : Coalgebra.comul (R := ℂ) f = f ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] f)
    {a b : AdjClass} (ha : a ≠ 1) (hb : b ≠ 1) : f.coeff (a * b) = 0 := by
  classical
  have heval := congrArg (fun t ↦ dualPairTensor t (HAdj.single a 1 ⊗ₜ[ℂ] HAdj.single b 1)) hf
  rw [dualPairTensor_comul, HAdj.single_mul_single, one_mul, ← HAdjDual.coeff_def, map_add,
    LinearMap.add_apply, dualPairTensor_tmul_apply, dualPairTensor_tmul_apply,
    one_eq_dualBasis_one] at heval
  simp only [dualPair_dualBasis_single, Ne.symm ha, Ne.symm hb, ↓reduceIte, mul_zero,
    zero_mul, add_zero] at heval; exact heval

/-- Corollary 4.1 (`main.tex` lines 3289–3297): a basis class `{M}` is connected if and only if
its dual basis element satisfies `Δ(f_{\{M\}}) = f_{\{M\}} ⊗ η + η ⊗ f_{\{M\}}`. -/
theorem cor_4_1_isConn_iff_comul_dualBasis (x : AdjClass) :
    x.IsConn ↔
      Coalgebra.comul (R := ℂ) (dualBasis x) =
        dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual) + (1 : HAdjDual) ⊗ₜ[ℂ] dualBasis x := by
  classical
  constructor
  · intro hx; obtain ⟨hx1, hfac⟩ := isConn_iff_ne_one_and_factor_trivial.mp hx
    rw [prop_4_1_comul_dualBasis_split hx1]
    have hempty : @Finset.filter _ (fun p : AdjClass × AdjClass ↦ p.1 ≠ 1 ∧ p.2 ≠ 1)
        (Classical.decPred _) x.factorPairs = ∅ := by
      rw [@Finset.filter_eq_empty_iff _ _ (Classical.decPred _)]; rintro ⟨a, b⟩ hab ⟨ha1, hb1⟩
      rcases hfac a b (AdjClass.mem_factorPairs_iff.mp hab) with rfl | rfl <;> contradiction
    rw [hempty, Finset.sum_empty, add_zero]
  · intro hcomul; rw [isConn_iff_ne_one_and_factor_trivial]; refine ⟨?_, fun a b hab ↦ ?_⟩
    · intro hx1; subst hx1
      rw [dualBasis_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def] at hcomul
      have heval := congrArg (fun t ↦ dualPairTensor t (1 ⊗ₜ[ℂ] 1)) hcomul
      simp only [dualPairTensor_tmul_apply, dualPair_one, Bialgebra.counit_one, mul_one,
        map_add, LinearMap.add_apply] at heval; norm_num at heval
    · by_contra hboth; push Not at hboth
      have h0 := coeff_eq_zero_of_primitive_factor hcomul hboth.1 hboth.2
      simp only [hab, HAdjDual.coeff_dualBasis, ↓reduceIte] at h0; exact one_ne_zero h0
/-- Corollary 4.1 (primitive-element formulation): `{M}` is connected iff `f_{\{M\}}` is a
primitive element of `HAdjDual`. -/
theorem cor_4_1_isConn_iff_isPrimitiveElem (x : AdjClass) :
    x.IsConn ↔ Bialgebra.IsPrimitiveElem ℂ (dualBasis x) := by
  rw [cor_4_1_isConn_iff_comul_dualBasis, Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul,
    add_comm (dualBasis x ⊗ₜ[ℂ] (1 : HAdjDual))]

section PrimitiveLie
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Support characterization for Equation (4.3): `f ∈ P(ℋ_{adj}^*)` if and only if every
basis class in `f.support` is connected. -/
theorem eq_4_3_mem_primitiveLieSubalgebra_iff (f : HAdjDual) :
    f ∈ Bialgebra.primitiveLieSubalgebra ℂ HAdjDual ↔ ∀ x ∈ f.support, x.IsConn := by
  classical
  rw [Bialgebra.mem_primitiveLieSubalgebra]; constructor
  · intro hf x hx; rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul] at hf
    have hcounit : f.coeff 1 = 0 := by
      rw [← hadjDual_counit_apply]; exact Bialgebra.counit_eq_zero_of_comul_eq_tmul_add_tmul hf
    rw [isConn_iff_ne_one_and_factor_trivial]; refine ⟨?_, fun a b hab ↦ ?_⟩
    · intro hx1; subst hx1; exact ((HAdjDual.mem_support_iff f 1).mp hx) hcounit
    · by_contra hboth; push Not at hboth
      have h0 := coeff_eq_zero_of_primitive_factor (hf.trans (add_comm _ _)) hboth.1 hboth.2
      rw [hab] at h0; exact ((HAdjDual.mem_support_iff f x).mp hx) h0
  · intro hconn; rw [← HAdjDual.sum_single f, ← Bialgebra.mem_primitiveLieSubalgebra]
    exact sum_mem fun x hx ↦
      (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual).smul_mem (f.coeff x)
        (Bialgebra.mem_primitiveLieSubalgebra.mpr
          ((cor_4_1_isConn_iff_isPrimitiveElem x).mp (hconn x hx)))
/-- Equation (4.3) (`main.tex` lines 3312–3316): the primitive Lie subalgebra
`P(ℋ_{adj}^*)` equals `Span_ℂ { f_{\{M\}} | {M} connected }`. -/
theorem eq_4_3_primitiveLieSubalgebra_eq_span :
    (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual : Submodule ℂ HAdjDual) =
      Submodule.span ℂ ((fun x : AdjClass ↦ dualBasis x) '' {x : AdjClass | x.IsConn}) := by
  ext f; rw [LieSubalgebra.mem_toSubmodule, eq_4_3_mem_primitiveLieSubalgebra_iff]
  refine ⟨fun hf ↦ ?_, fun hf x hx ↦ hadjDualBases.mem_of_mem_span hf x
    ((HAdjDual.mem_support_iff f x).mp hx)⟩
  rw [← HAdjDual.sum_single f]
  exact sum_mem fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hf x hx, rfl⟩)
/-- Lie-bracket closure on connected dual basis elements: `[f_{\{M\}}, f_{\{N\}}]` lies in
`Span_ℂ { f_{\{P\}} | {P} connected }`. -/
theorem eq_4_3_bracket_dualBasis_mem {x y : AdjClass} (hx : x.IsConn) (hy : y.IsConn) :
    dualBasis x * dualBasis y - dualBasis y * dualBasis x ∈
      Submodule.span ℂ ((fun z : AdjClass ↦ dualBasis z) '' {z : AdjClass | z.IsConn}) := by
  rw [← eq_4_3_primitiveLieSubalgebra_eq_span, LieSubalgebra.mem_toSubmodule]
  exact (Bialgebra.primitiveLieSubalgebra ℂ HAdjDual).lie_mem
    ((cor_4_1_isConn_iff_isPrimitiveElem x).mp hx)
    ((cor_4_1_isConn_iff_isPrimitiveElem y).mp hy)
end PrimitiveLie

end Papers.arxiv_2309_05009
