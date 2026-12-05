module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.Reachability

/-!
# The 2-Dimensional Affine Lie Group and Linear Control System Trajectories

This module formalizes the foundational part of Section 3.2 (`main.tex:761-822`) of Cavalheiro,
Santana, Cossich, and Ayala, *Controllability of discrete-time linear systems on solvable Lie
groups* (`arXiv:2302.00145v6`):

* The 2-dimensional connected non-abelian solvable Lie group `Aff2` (`Aff(2, ℝ) = ℝ⁺ ⋉ ℝ`);
* Automorphisms `aff2Aut a d hd`, iterates `aff2Aut_iterate`, linear control systems
  `aff2LinearSystem`, explicit trajectory formulas `aff2LinearSystem_traj_one` and
  `aff2LinearSystem_traj`, and the non-accessibility remark when `h(u) = 1`.

Accessibility criteria, openness criteria (`Proposition opennessofR`), and controllability for
`d = 1` appear in `AffineCriteria.lean`, with sharpness counterexamples in
`AffineCounterexample.lean`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Topology

/-! ### 1. The 2-Dimensional Affine Lie Group `Aff2` -/

section Aff2Group

/-- The 2-dimensional affine Lie group `Aff(2, ℝ) = ℝ⁺ ⋉ ℝ` (`main.tex:763-768`), realized as the
open right half-plane `{(x, y) ∈ ℝ² | 0 < x}` with product `(x₁, y₁) · (x₂, y₂) =
(x₁ x₂, y₂ + x₂ y₁)`. -/
@[ext]
structure Aff2 where
  /-- The positive scaling coordinate `x ∈ ℝ⁺`. -/
  x : ℝ
  /-- Positivity of the scaling coordinate `0 < x`. -/
  hx : 0 < x
  /-- The translation coordinate `y ∈ ℝ`. -/
  y : ℝ

/-- Coordinate embedding `Aff2 → ℝ × ℝ` onto the open right half-plane. -/
def Aff2.toProd (p : Aff2) : ℝ × ℝ := (p.x, p.y)

@[simp] theorem Aff2.toProd_apply (p : Aff2) : p.toProd = (p.x, p.y) := by simp [Aff2.toProd]

theorem Aff2.toProd_injective : Function.Injective Aff2.toProd := by
  intro p q h
  simp only [Aff2.toProd, Prod.mk.injEq] at h
  exact Aff2.ext h.1 h.2

noncomputable instance : Mul Aff2 :=
  ⟨fun p q ↦ ⟨p.x * q.x, mul_pos p.hx q.hx, q.y + q.x * p.y⟩⟩

noncomputable instance : One Aff2 :=
  ⟨⟨1, zero_lt_one, 0⟩⟩

noncomputable instance : Inv Aff2 :=
  ⟨fun p ↦ ⟨p.x⁻¹, inv_pos.mpr p.hx, -p.x⁻¹ * p.y⟩⟩

@[simp] theorem Aff2.one_x : (1 : Aff2).x = 1 := (rfl)
@[simp] theorem Aff2.one_y : (1 : Aff2).y = 0 := (rfl)
@[simp] theorem Aff2.mul_x (p q : Aff2) : (p * q).x = p.x * q.x := (rfl)
@[simp] theorem Aff2.mul_y (p q : Aff2) : (p * q).y = q.y + q.x * p.y := (rfl)
@[simp] theorem Aff2.inv_x (p : Aff2) : p⁻¹.x = p.x⁻¹ := (rfl)
@[simp] theorem Aff2.inv_y (p : Aff2) : p⁻¹.y = -p.x⁻¹ * p.y := (rfl)

noncomputable instance : Group Aff2 where
  mul_assoc p q r :=
    Aff2.ext (by simp only [Aff2.mul_x]; ring) (by simp only [Aff2.mul_x, Aff2.mul_y]; ring)
  one_mul p := Aff2.ext (by simp) (by simp)
  mul_one p := Aff2.ext (by simp) (by simp)
  inv_mul_cancel p := by
    have hx : p.x ≠ 0 := p.hx.ne'
    refine Aff2.ext (by simp [inv_mul_cancel₀ hx]) ?_
    simp only [Aff2.mul_y, Aff2.inv_y, Aff2.one_y]
    calc p.y + p.x * (-p.x⁻¹ * p.y) = (1 - p.x * p.x⁻¹) * p.y := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hx, sub_self, zero_mul]

/-- `Aff2` is non-abelian (`main.tex:763`). -/
theorem aff2_not_commutative : ¬ ∀ p q : Aff2, p * q = q * p := by
  intro hcomm
  have h := congrArg Aff2.y (hcomm ⟨2, by norm_num, 0⟩ ⟨1, zero_lt_one, 1⟩)
  simp at h

instance : TopologicalSpace Aff2 := TopologicalSpace.induced Aff2.toProd inferInstance

theorem Aff2.range_toProd : Set.range Aff2.toProd = {q : ℝ × ℝ | 0 < q.1} := by
  ext ⟨x, y⟩
  simp only [Set.mem_range, Aff2.toProd, Prod.mk.injEq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨p, hp1, _⟩ ↦ hp1 ▸ p.hx, fun hx ↦ ⟨⟨x, hx, y⟩, rfl, rfl⟩⟩

theorem Aff2.isOpenEmbedding_toProd : Topology.IsOpenEmbedding Aff2.toProd where
  eq_induced := rfl
  injective := Aff2.toProd_injective
  isOpen_range := by rw [Aff2.range_toProd]; exact isOpen_lt continuous_const continuous_fst

instance : T2Space Aff2 := Aff2.isOpenEmbedding_toProd.isEmbedding.t2Space

instance : ConnectedSpace Aff2 := by
  let expChart : ℝ × ℝ → Aff2 := fun q ↦ ⟨Real.exp q.1, Real.exp_pos q.1, q.2⟩
  have hcont : Continuous expChart := by
    rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
    exact (Real.continuous_exp.comp continuous_fst).prodMk continuous_snd
  have hsurj : Function.Surjective expChart := fun p ↦
    ⟨(Real.log p.x, p.y), Aff2.ext (Real.exp_log p.hx) rfl⟩
  rw [connectedSpace_iff_univ, ← hsurj.range_eq]
  exact isConnected_range hcont

noncomputable instance : ChartedSpace (ℝ × ℝ) Aff2 :=
  Aff2.isOpenEmbedding_toProd.isLocalHomeomorph.chartedSpaceComap

instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff2 :=
  Aff2.isOpenEmbedding_toProd.isLocalHomeomorph.isManifold_chartedSpaceComap

instance : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff2 := by
  have hp := Aff2.isOpenEmbedding_toProd.isLocalHomeomorph
  have hprod : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Aff2.toProd := hp.contMDiff_chartedSpaceComap
  have hx_cont : Continuous (fun p : Aff2 ↦ p.x) := by
    have heq : (fun p : Aff2 ↦ p.x) = Prod.fst ∘ Aff2.toProd :=
      funext fun p ↦ (congrArg Prod.fst (Aff2.toProd_apply p)).symm
    rw [heq]
    exact continuous_fst.comp Aff2.isOpenEmbedding_toProd.continuous
  have hy_cont : Continuous (fun p : Aff2 ↦ p.y) := by
    have heq : (fun p : Aff2 ↦ p.y) = Prod.snd ∘ Aff2.toProd :=
      funext fun p ↦ (congrArg Prod.snd (Aff2.toProd_apply p)).symm
    rw [heq]
    exact continuous_snd.comp Aff2.isOpenEmbedding_toProd.continuous
  have hne : ∀ p : Aff2, p.x ≠ 0 := fun p ↦ p.hx.ne'
  have hx_md : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.x) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp hprod).congr fun p ↦ by
      simp [Aff2.toProd_apply]
  have hy_md : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : Aff2 ↦ p.y) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp hprod).congr fun p ↦ by
      simp [Aff2.toProd_apply]
  refine
    { contMDiff_mul := by
        rw [hp.contMDiff_chartedSpaceComap_iff]
        refine ⟨?_, ?_⟩
        · rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
          have heq : Aff2.toProd ∘ (fun p : Aff2 × Aff2 ↦ p.1 * p.2) =
              fun p : Aff2 × Aff2 ↦ (p.1.x * p.2.x, p.2.y + p.2.x * p.1.y) := by
            funext p; simp [Aff2.toProd_apply]
          rw [heq]
          exact ((hx_cont.comp continuous_fst).mul (hx_cont.comp continuous_snd)).prodMk
            ((hy_cont.comp continuous_snd).add
              ((hx_cont.comp continuous_snd).mul (hy_cont.comp continuous_fst)))
        · exact (((hx_md.comp contMDiff_fst).mul (hx_md.comp contMDiff_snd)).prodMk_space
            ((hy_md.comp contMDiff_snd).add
              ((hx_md.comp contMDiff_snd).mul (hy_md.comp contMDiff_fst)))).congr
            fun p ↦ by simp [Aff2.toProd_apply]
      contMDiff_inv := by
        rw [hp.contMDiff_chartedSpaceComap_iff]
        refine ⟨?_, ?_⟩
        · rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
          have heq : Aff2.toProd ∘ (fun p : Aff2 ↦ p⁻¹) =
              fun p : Aff2 ↦ (p.x⁻¹, -p.x⁻¹ * p.y) := by
            funext p; simp [Aff2.toProd_apply]
          rw [heq]
          exact (hx_cont.inv₀ hne).prodMk ((hx_cont.inv₀ hne).neg.mul hy_cont)
        · exact ((hx_md.inv₀ hne).prodMk_space ((hx_md.inv₀ hne).neg.mul hy_md)).congr
            fun p ↦ by simp [Aff2.toProd_apply] }

/-- The Lie algebra of `Aff2` is 2-dimensional and hence solvable (`main.tex:763`). -/
noncomputable instance instIsSolvableLieAlgebraAff2 :
    LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2) := by
  have hIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2)
  let L := LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2
  have : FiniteDimensional ℝ L := Module.Finite.equiv hIso.toLinearEquiv.symm
  have hfin : Module.finrank ℝ L ≤ 2 := by
    rw [hIso.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1 := by
    by_contra hgt
    have hle2 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ Module.finrank ℝ L :=
      Submodule.finrank_le _
    have heq2 : Module.finrank ℝ L = 2 := by omega
    let b : Module.Basis (Fin 2) ℝ L := Module.finBasisOfFinrankEq ℝ L heq2
    have hle_span :
        (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ Submodule.span ℝ {⁅b 0, b 1⁆} := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span']
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, -, y, -, rfl⟩
      rw [SetLike.mem_coe, ← b.sum_repr x, ← b.sum_repr y, Fin.sum_univ_two, Fin.sum_univ_two]
      have hbr :
          ⁅(b.repr x) 0 • b 0 + (b.repr x) 1 • b 1,
            (b.repr y) 0 • b 0 + (b.repr y) 1 • b 1⁆ =
          ((b.repr x) 0 * (b.repr y) 1 - (b.repr x) 1 * (b.repr y) 0) • ⁅b 0, b 1⁆ := by
        rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
          lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, ← lie_skew (b 1) (b 0)]
        module
      rw [hbr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hspan_le : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1 :=
      (Submodule.finrank_mono hle_span).trans (finrank_span_le_card _ |>.trans (by simp))
    omega
  refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
  rw [LieAlgebra.derivedSeries_def, show (2 : ℕ) = 1 + 1 from rfl,
    LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def, eq_bot_iff]
  intro z hz
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
  refine Submodule.span_le.mpr ?_ hz
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_bot]
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h1
  obtain ⟨cx, hcx⟩ := hv ⟨x, hx⟩
  obtain ⟨cy, hcy⟩ := hv ⟨y, hy⟩
  have hx' : x = cx • (v : L) := congrArg Subtype.val hcx.symm
  have hy' : y = cy • (v : L) := congrArg Subtype.val hcy.symm
  rw [hx', hy']
  simp

end Aff2Group

/-! ### 2. Automorphisms, Linear Control Systems, and Trajectories on `Aff2` -/

section Aff2Systems

/-- Automorphism `φ(x, y) = (x, a (x - 1) + d y)` of `Aff2` for `d ≠ 0` and `a ∈ ℝ`
(`main.tex:769-772, 776`). -/
noncomputable def aff2Aut (a d : ℝ) (hd : d ≠ 0) : Aff2 ≃ₜ* Aff2 where
  toFun p := ⟨p.x, p.hx, a * (p.x - 1) + d * p.y⟩
  invFun p := ⟨p.x, p.hx, (-a / d) * (p.x - 1) + p.y / d⟩
  left_inv p := by
    apply Aff2.toProd_injective
    simp only [Aff2.toProd_apply]
    refine Prod.ext rfl ?_
    field_simp [hd]; ring
  right_inv p := by
    apply Aff2.toProd_injective
    simp only [Aff2.toProd_apply]
    refine Prod.ext rfl ?_
    field_simp [hd]; ring
  map_mul' p q := by
    apply Aff2.toProd_injective
    simp only [Aff2.toProd_apply, Aff2.mul_x, Aff2.mul_y]
    refine Prod.ext rfl ?_
    ring
  continuous_toFun := by
    rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
    have hx : Continuous (fun p : Aff2 ↦ p.x) := by
      have heq : (fun p : Aff2 ↦ p.x) = Prod.fst ∘ Aff2.toProd :=
        funext fun p ↦ (congrArg Prod.fst (Aff2.toProd_apply p)).symm
      rw [heq]; exact continuous_fst.comp Aff2.isOpenEmbedding_toProd.continuous
    have hy : Continuous (fun p : Aff2 ↦ p.y) := by
      have heq : (fun p : Aff2 ↦ p.y) = Prod.snd ∘ Aff2.toProd :=
        funext fun p ↦ (congrArg Prod.snd (Aff2.toProd_apply p)).symm
      rw [heq]; exact continuous_snd.comp Aff2.isOpenEmbedding_toProd.continuous
    have heq : (fun p : Aff2 ↦
        (⟨p.x, p.hx, a * (p.x - 1) + d * p.y⟩ : Aff2).toProd) =
        fun p : Aff2 ↦ (p.x, a * (p.x - 1) + d * p.y) := by
      funext p; simp [Aff2.toProd_apply]
    change Continuous (fun p : Aff2 ↦ (⟨p.x, p.hx, a * (p.x - 1) + d * p.y⟩ : Aff2).toProd)
    rw [heq]
    exact hx.prodMk
      ((continuous_const.mul (hx.sub continuous_const)).add (continuous_const.mul hy))
  continuous_invFun := by
    rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
    have hx : Continuous (fun p : Aff2 ↦ p.x) := by
      have heq : (fun p : Aff2 ↦ p.x) = Prod.fst ∘ Aff2.toProd :=
        funext fun p ↦ (congrArg Prod.fst (Aff2.toProd_apply p)).symm
      rw [heq]; exact continuous_fst.comp Aff2.isOpenEmbedding_toProd.continuous
    have hy : Continuous (fun p : Aff2 ↦ p.y) := by
      have heq : (fun p : Aff2 ↦ p.y) = Prod.snd ∘ Aff2.toProd :=
        funext fun p ↦ (congrArg Prod.snd (Aff2.toProd_apply p)).symm
      rw [heq]; exact continuous_snd.comp Aff2.isOpenEmbedding_toProd.continuous
    have heq : (fun p : Aff2 ↦
        (⟨p.x, p.hx, (-a / d) * (p.x - 1) + p.y / d⟩ : Aff2).toProd) =
        fun p : Aff2 ↦ (p.x, (-a / d) * (p.x - 1) + p.y / d) := by
      funext p; simp [Aff2.toProd_apply]
    change Continuous (fun p : Aff2 ↦
      (⟨p.x, p.hx, (-a / d) * (p.x - 1) + p.y / d⟩ : Aff2).toProd)
    rw [heq]
    exact hx.prodMk ((continuous_const.mul (hx.sub continuous_const)).add (hy.div_const d))

@[simp] theorem aff2Aut_x (a d : ℝ) (hd : d ≠ 0) (p : Aff2) :
    (aff2Aut a d hd p).x = p.x := by
  simp only [aff2Aut]; rfl

@[simp] theorem aff2Aut_y (a d : ℝ) (hd : d ≠ 0) (p : Aff2) :
    (aff2Aut a d hd p).y = a * (p.x - 1) + d * p.y := by
  simp only [aff2Aut]; rfl

theorem aff2Aut_symm_eq (a d : ℝ) (hd : d ≠ 0) (p : Aff2) :
    (aff2Aut a d hd).symm p = ⟨p.x, p.hx, (-a / d) * (p.x - 1) + p.y / d⟩ := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  apply Aff2.toProd_injective
  simp only [Aff2.toProd_apply, aff2Aut_x, aff2Aut_y]
  refine Prod.ext rfl ?_
  field_simp [hd]; ring

@[simp] theorem aff2Aut_symm_x (a d : ℝ) (hd : d ≠ 0) (p : Aff2) :
    ((aff2Aut a d hd).symm p).x = p.x := by rw [aff2Aut_symm_eq]

@[simp] theorem aff2Aut_symm_y (a d : ℝ) (hd : d ≠ 0) (p : Aff2) :
    ((aff2Aut a d hd).symm p).y = (-a / d) * (p.x - 1) + p.y / d := by rw [aff2Aut_symm_eq]

/-- Closed-form `k`-th iterate `f₀^k(x, y) = (x, a (x - 1) ∑_{j=0}^{k-1} d^j + d^k y)`
(`main.tex:791-793`). -/
theorem aff2Aut_iterate (a d : ℝ) (hd : d ≠ 0) (k : ℕ) (p : Aff2) :
    ((aff2Aut a d hd)^[k] p).x = p.x ∧
      ((aff2Aut a d hd)^[k] p).y =
        a * (p.x - 1) * (∑ j ∈ Finset.range k, d ^ j) + d ^ k * p.y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', aff2Aut_x, aff2Aut_y, ih.1, ih.2,
      Finset.sum_range_succ']
    refine ⟨rfl, ?_⟩
    have hsum : d * (a * (p.x - 1) * ∑ j ∈ Finset.range k, d ^ j) =
        a * (p.x - 1) * ∑ j ∈ Finset.range k, d ^ (j + 1) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']; ring
    calc a * (p.x - 1) + d * (a * (p.x - 1) * (∑ j ∈ Finset.range k, d ^ j) + d ^ k * p.y)
        = a * (p.x - 1) + d * (a * (p.x - 1) * ∑ j ∈ Finset.range k, d ^ j) +
            d ^ (k + 1) * p.y := by ring
      _ = a * (p.x - 1) * (∑ j ∈ Finset.range k, d ^ (j + 1) + 1) + d ^ (k + 1) * p.y := by
          rw [hsum]; ring

/-- Automorphism classification for `Aff2` (`main.tex:768-772`): every continuous group
automorphism of `Aff2` has the form `aff2Aut a d hd` for some `a ∈ ℝ` and `d ≠ 0`. -/
theorem aff2Aut_classification (φ : Aff2 ≃ₜ* Aff2) :
    ∃ (a d : ℝ) (hd : d ≠ 0), φ = aff2Aut a d hd := by
  have hx_cont : Continuous (fun p : Aff2 ↦ p.x) :=
    continuous_fst.comp Aff2.isOpenEmbedding_toProd.continuous
  have hy_cont : Continuous (fun p : Aff2 ↦ p.y) :=
    continuous_snd.comp Aff2.isOpenEmbedding_toProd.continuous
  let mkY : ℝ → Aff2 := fun y ↦ ⟨1, zero_lt_one, y⟩
  have hmkY_cont : Continuous mkY := by
    rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuous_iff]
    exact (continuous_const (y := (1 : ℝ))).prodMk continuous_id
  have hmkY_add : ∀ y₁ y₂ : ℝ, mkY (y₁ + y₂) = mkY y₁ * mkY y₂ := fun y₁ y₂ ↦
    Aff2.ext (by simp [mkY]) (by simp [mkY]; ring)
  have hcomm_x : ∀ y : ℝ,
      (⟨2, by norm_num, 0⟩ : Aff2) * mkY y * (⟨2, by norm_num, 0⟩ : Aff2)⁻¹ * (mkY y)⁻¹ =
        mkY (-y / 2) := fun y ↦ by
    apply Aff2.ext
    · simp only [mkY, Aff2.mul_x, Aff2.inv_x]; norm_num
    · simp only [mkY, Aff2.mul_y, Aff2.inv_x, Aff2.inv_y]; ring
  have hφ_mkY_x : ∀ y : ℝ, (φ (mkY y)).x = 1 := by
    intro y
    have hcomm := congrArg (fun p ↦ (φ p).x) (hcomm_x (-2 * y))
    have harg : -(-2 * y) / 2 = y := by ring
    rw [harg, map_mul, map_mul, map_mul, map_inv, map_inv] at hcomm
    simp only [Aff2.mul_x, Aff2.inv_x] at hcomm
    have h2 : (φ ⟨2, by norm_num, 0⟩).x ≠ 0 := (φ ⟨2, by norm_num, 0⟩).hx.ne'
    have hy : (φ (mkY (-(2 * y)))).x ≠ 0 := (φ (mkY (-(2 * y)))).hx.ne'
    rw [← hcomm]
    field_simp [h2, hy]
  let ψHom : ℝ →+ ℝ :=
    { toFun := fun y ↦ (φ (mkY y)).y
      map_zero' := by
        have h0 : mkY 0 = (1 : Aff2) := Aff2.ext rfl rfl
        rw [h0, map_one]; simp
      map_add' := fun y₁ y₂ ↦ by
        rw [hmkY_add, map_mul, Aff2.mul_y, hφ_mkY_x y₂, one_mul, add_comm] }
  have hψ_cont : Continuous ψHom := hy_cont.comp (φ.continuous.comp hmkY_cont)
  let d : ℝ := ψHom 1
  have hψ_rat : ∀ q : ℚ, ψHom (q : ℝ) = d * (q : ℝ) := fun q ↦ by
    have hq_eq : (q.den : ℕ) • (q : ℝ) = (q.num : ℤ) • (1 : ℝ) := by
      simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_def]
      field_simp [Nat.cast_ne_zero.mpr q.den_nz]
    have hmul := congrArg ψHom hq_eq
    rw [map_nsmul, map_zsmul] at hmul
    simp only [nsmul_eq_mul, zsmul_eq_mul] at hmul
    have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc ψHom (q : ℝ) = ((q.den : ℝ) * ψHom (q : ℝ)) / q.den := by field_simp [hden]
      _ = ((q.num : ℝ) * d) / q.den := by rw [hmul]
      _ = d * ((q.num : ℝ) / q.den) := by ring
      _ = d * (q : ℝ) := by conv_rhs => rw [Rat.cast_def]
  have hψ_eq : ∀ y : ℝ, ψHom y = d * y :=
    congrFun (Rat.denseRange_cast.equalizer hψ_cont (continuous_const.mul continuous_id)
      (funext hψ_rat))
  have hd : d ≠ 0 := by
    intro hd0
    have h1 : φ (mkY 1) = (1 : Aff2) := Aff2.ext (hφ_mkY_x 1) hd0
    have hinj := φ.injective (h1.trans (map_one φ).symm)
    have hy := congrArg Aff2.y hinj
    simp [mkY] at hy
  let mkX : ∀ x : ℝ, 0 < x → Aff2 := fun x hx ↦ ⟨x, hx, 0⟩
  have hconj : ∀ (x : ℝ) (hx : 0 < x),
      mkX x hx * mkY 1 * (mkX x hx)⁻¹ = mkY x⁻¹ := fun x hx ↦
    Aff2.ext (by simp [mkX, mkY, mul_inv_cancel₀ hx.ne']) (by simp [mkX, mkY])
  have hφ_mkX_x : ∀ (x : ℝ) (hx : 0 < x), (φ (mkX x hx)).x = x := by
    intro x hx
    have hmul := congrArg (fun p ↦ (φ p).y) (hconj x hx)
    rw [map_mul, map_mul, map_inv, Aff2.mul_y, Aff2.mul_y, Aff2.inv_x, Aff2.inv_y,
      hφ_mkY_x 1] at hmul
    have hXne : (φ (mkX x hx)).x ≠ 0 := (φ (mkX x hx)).hx.ne'
    have hlhs : -((φ (mkX x hx)).x)⁻¹ * (φ (mkX x hx)).y +
        ((φ (mkX x hx)).x)⁻¹ * ((φ (mkY 1)).y + 1 * (φ (mkX x hx)).y) =
        d * ((φ (mkX x hx)).x)⁻¹ := by
      have hy1 : (φ (mkY 1)).y = d := rfl
      rw [hy1]; ring
    have hrhs : (φ (mkY x⁻¹)).y = d * x⁻¹ := hψ_eq x⁻¹
    rw [hlhs, hrhs] at hmul
    exact inv_injective (mul_left_cancel₀ hd hmul)
  let a : ℝ := (φ ⟨2, by norm_num, 0⟩).y
  have hφ_mkX_y : ∀ (x : ℝ) (hx : 0 < x), (φ (mkX x hx)).y = a * (x - 1) := by
    intro x hx
    have hcomm : mkX x hx * mkX 2 (by norm_num) = mkX 2 (by norm_num) * mkX x hx :=
      Aff2.ext (by simp [mkX]; ring) (by simp [mkX])
    have heq := congrArg (fun p ↦ (φ p).y) hcomm
    rw [map_mul, map_mul, Aff2.mul_y, Aff2.mul_y, hφ_mkX_x x hx,
      hφ_mkX_x 2 (by norm_num)] at heq
    have ha : (φ (mkX 2 (by norm_num))).y = a := rfl
    rw [ha] at heq
    linarith
  refine ⟨a, d, hd, DFunLike.ext φ (aff2Aut a d hd) fun p ↦ ?_⟩
  have hdec : p = mkX p.x p.hx * mkY p.y := Aff2.ext (by simp [mkX, mkY]) (by simp [mkX, mkY])
  conv_lhs => rw [hdec]
  rw [map_mul]
  exact Aff2.ext
    (by simp only [Aff2.mul_x, hφ_mkX_x, hφ_mkY_x, aff2Aut_x, mul_one])
    (by
      simp only [Aff2.mul_y, hφ_mkX_y, hφ_mkY_x, aff2Aut_y]
      have hpy : (φ (mkY p.y)).y = d * p.y := hψ_eq p.y
      rw [hpy, one_mul, add_comm])

private noncomputable def posScale {V : Type*} (h : V → ℝ) (u : V) : ℝ :=
  if 0 < h u then h u else 1

private theorem posScale_pos {V : Type*} (h : V → ℝ) (u : V) : 0 < posScale h u := by
  dsimp only [posScale]; split_ifs with hpos <;> [exact hpos; exact zero_lt_one]

private theorem posScale_eq_of_pos {V : Type*} {h : V → ℝ} {u : V} (hu : 0 < h u) :
    posScale h u = h u := by
  simp [posScale, hu]

/-- Discrete-time linear control system `f_u(x, y) = (h(u) x, a (x - 1) + d y + g(u) x)` on `Aff2`
(`main.tex:772-790`). -/
noncomputable def aff2LinearSystem (a d : ℝ) (hd : d ≠ 0)
    {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
    (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 (0 : V))
    (h g : V → ℝ) (hh_cont : ContinuousOn h U) (hg_cont : ContinuousOn g U)
    (hh_pos : ∀ u ∈ U, 0 < h u) (hh0 : h 0 = 1) (hg0 : g 0 = 0) :
    LinearControlSystem 𝓘(ℝ, ℝ × ℝ) Aff2 U where
  isCompact_U := hU_comp
  nhds_zero_U := hU_nhds
  f₀ := aff2Aut a d hd
  f p u := ⟨posScale h u * p.x, mul_pos (posScale_pos h u) p.hx,
    a * (p.x - 1) + d * p.y + g u * p.x⟩
  f_zero p := by
    have h0 : 0 < h 0 := by rw [hh0]; exact zero_lt_one
    apply Aff2.toProd_injective
    simp only [Aff2.toProd_apply, aff2Aut_x, aff2Aut_y, posScale_eq_of_pos h0, hh0, one_mul, hg0]
    refine Prod.ext rfl ?_
    ring
  transl u hu p := by
    apply Aff2.toProd_injective
    simp only [Aff2.toProd_apply, Aff2.mul_x, Aff2.mul_y, aff2Aut_x, aff2Aut_y,
      Aff2.one_x, Aff2.one_y]
    refine Prod.ext (by ring) (by ring)
  continuousOn_f_one := by
    rw [Aff2.isOpenEmbedding_toProd.isEmbedding.continuousOn_iff]
    have heq : Set.EqOn
        (fun u : V ↦ (⟨posScale h u * (1 : Aff2).x, mul_pos (posScale_pos h u) (1 : Aff2).hx,
          a * ((1 : Aff2).x - 1) + d * (1 : Aff2).y + g u * (1 : Aff2).x⟩ : Aff2).toProd)
        (fun u : V ↦ (h u, g u)) U := by
      intro u hu
      simp only [Aff2.toProd_apply, Aff2.one_x, Aff2.one_y, posScale_eq_of_pos (hh_pos u hu),
        mul_one, sub_self, mul_zero, add_zero, zero_add]
    exact (hh_cont.prodMk hg_cont).congr heq

section SystemProperties

variable {a d : ℝ} {hd : d ≠ 0} {V : Type*} [TopologicalSpace V] [Zero V] {U : Set V}
  {hU_comp : IsCompact U} {hU_nhds : U ∈ 𝓝 (0 : V)}
  {h g : V → ℝ} {hh_cont : ContinuousOn h U} {hg_cont : ContinuousOn g U}
  {hh_pos : ∀ u ∈ U, 0 < h u} {hh0 : h 0 = 1} {hg0 : g 0 = 0}

@[simp] theorem aff2LinearSystem_f₀ :
    (aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0).f₀ =
      aff2Aut a d hd := by
  simp only [aff2LinearSystem]

theorem aff2LinearSystem_f_x_of_pos (p : Aff2) {u : V} (hu : 0 < h u) :
    ((aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0).f p u).x =
      h u * p.x := by
  simp only [aff2LinearSystem, posScale_eq_of_pos hu]

theorem aff2LinearSystem_f_x (p : Aff2) {u : V} (hu : u ∈ U) :
    ((aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0).f p u).x =
      h u * p.x :=
  aff2LinearSystem_f_x_of_pos p (hh_pos u hu)

theorem aff2LinearSystem_f_y (p : Aff2) (u : V) :
    ((aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0).f p u).y =
      a * (p.x - 1) + d * p.y + g u * p.x := by
  simp only [aff2LinearSystem]

/-- Closed-form trajectory `φ(k, (1, 0), u)` from the identity (`main.tex:795-808`). -/
theorem aff2LinearSystem_traj_one (u : ControlSeq U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    sys.traj 0 1 u = 1 ∧
      (sys.traj 1 1 u).x = h (u 0).1 ∧
      (sys.traj 1 1 u).y = g (u 0).1 ∧
      ∀ k ≥ 2,
        (sys.traj k 1 u).x = ∏ j ∈ Finset.range k, h (u (k - 1 - j)).1 ∧
        (sys.traj k 1 u).y =
          -a * (∑ j ∈ Finset.range (k - 1), d ^ j) + d ^ (k - 1) * g (u 0).1 +
            ∑ j ∈ Finset.range (k - 1),
              d ^ (k - 2 - j) * (a + g (u (j + 1)).1) *
                (∏ i ∈ Finset.range (j + 1), h (u i).1) := by
  intro sys
  have h1x : (sys.traj 1 1 u).x = h (u 0).1 := by
    rw [LinearControlSystem.traj_succ, LinearControlSystem.traj_zero,
      aff2LinearSystem_f_x 1 (u 0).2, Aff2.one_x, mul_one]
  have h1y : (sys.traj 1 1 u).y = g (u 0).1 := by
    rw [LinearControlSystem.traj_succ, LinearControlSystem.traj_zero,
      aff2LinearSystem_f_y, Aff2.one_x, Aff2.one_y]; ring
  refine ⟨LinearControlSystem.traj_zero sys 1 u, h1x, h1y, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, LinearControlSystem.traj_succ,
      aff2LinearSystem_f_x _ (u 1).2, aff2LinearSystem_f_y, h1x, h1y]
    refine ⟨by simp [Finset.prod_range_succ], ?_⟩
    norm_num
    ring
  | succ m ihm =>
    have hsucc : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hsucc, LinearControlSystem.traj_succ,
      aff2LinearSystem_f_x _ (u (m + 2)).2, aff2LinearSystem_f_y,
      (ihm (by omega)).1, (ihm (by omega)).2]
    have hprod_refl : ∀ n : ℕ,
        ∏ j ∈ Finset.range (n + 1), h (u (n - j)).1 =
          ∏ i ∈ Finset.range (n + 1), h (u i).1 := fun n ↦
      Finset.prod_range_reflect (fun i ↦ h (u i).1) (n + 1)
    have hx_prev : ∏ j ∈ Finset.range (m + 2), h (u (m + 2 - 1 - j)).1 =
        ∏ i ∈ Finset.range (m + 2), h (u i).1 := by
      simpa only [show m + 2 - 1 = m + 1 by omega] using hprod_refl (m + 1)
    refine ⟨?_, ?_⟩
    · rw [hx_prev, show m + 2 + 1 - 1 = m + 2 by omega, hprod_refl (m + 2)]
      conv_rhs => rw [Finset.prod_range_succ]
      exact mul_comm _ _
    · rw [hx_prev, show m + 2 + 1 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega]
      have htail :
          d * ∑ j ∈ Finset.range (m + 1),
              d ^ (m + 2 - 2 - j) * (a + g (u (j + 1)).1) *
                ∏ i ∈ Finset.range (j + 1), h (u i).1 =
            ∑ j ∈ Finset.range (m + 1),
              d ^ (m + 2 - 1 - j) * (a + g (u (j + 1)).1) *
                ∏ i ∈ Finset.range (j + 1), h (u i).1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 2 - 1 - j = (m + 2 - 2 - j) + 1 by omega, pow_succ']; ring
      have hdsum : d * ∑ j ∈ Finset.range (m + 1), d ^ j =
          ∑ j ∈ Finset.range (m + 1), d ^ (j + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      calc a * (∏ i ∈ Finset.range (m + 2), h (u i).1 - 1) +
            d * (-a * ∑ j ∈ Finset.range (m + 1), d ^ j + d ^ (m + 1) * g (u 0).1 +
              ∑ j ∈ Finset.range (m + 1),
                d ^ (m + 2 - 2 - j) * (a + g (u (j + 1)).1) *
                  ∏ i ∈ Finset.range (j + 1), h (u i).1) +
            g (u (m + 2)).1 * ∏ i ∈ Finset.range (m + 2), h (u i).1
          = -a * ((d * ∑ j ∈ Finset.range (m + 1), d ^ j) + 1) +
              d ^ (m + 2) * g (u 0).1 +
              (d * ∑ j ∈ Finset.range (m + 1),
                d ^ (m + 2 - 2 - j) * (a + g (u (j + 1)).1) *
                  ∏ i ∈ Finset.range (j + 1), h (u i).1) +
              (a + g (u (m + 2)).1) * ∏ i ∈ Finset.range (m + 2), h (u i).1 := by ring
        _ = -a * (∑ j ∈ Finset.range (m + 2), d ^ j) +
              d ^ (m + 2) * g (u 0).1 +
              ∑ j ∈ Finset.range (m + 2),
                d ^ (m + 2 - 1 - j) * (a + g (u (j + 1)).1) *
                  ∏ i ∈ Finset.range (j + 1), h (u i).1 := by
            rw [hdsum, htail, Finset.sum_range_succ' (fun j ↦ d ^ j) (m + 1)]
            have hsplit :
                ∑ j ∈ Finset.range (m + 2),
                  d ^ (m + 2 - 1 - j) * (a + g (u (j + 1)).1) *
                    ∏ i ∈ Finset.range (j + 1), h (u i).1 =
                (∑ j ∈ Finset.range (m + 1),
                  d ^ (m + 2 - 1 - j) * (a + g (u (j + 1)).1) *
                    ∏ i ∈ Finset.range (j + 1), h (u i).1) +
                  (a + g (u (m + 2)).1) * ∏ i ∈ Finset.range (m + 2), h (u i).1 := by
              rw [show m + 2 = (m + 1) + 1 by omega, Finset.sum_range_succ]
              simp only [show m + 1 + 1 - 1 - (m + 1) = 0 by omega, pow_zero, one_mul,
                show m + 1 + 1 = m + 2 by omega]
            rw [hsplit]
            ring

/-- Closed-form trajectory `φ(k, (x, y), u)` from an arbitrary initial state
(`main.tex:810-815`). -/
theorem aff2LinearSystem_traj {k : ℕ} (hk : 1 ≤ k) (p : Aff2) (u : ControlSeq U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    (sys.traj k p u).x = (∏ j ∈ Finset.range k, h (u (k - 1 - j)).1) * p.x ∧
      (sys.traj k p u).y =
        d ^ (k - 1) * (a + g (u 0).1) * p.x +
          (∑ j ∈ Finset.range (k - 1),
            d ^ (k - 2 - j) * (a + g (u (j + 1)).1) *
              (∏ i ∈ Finset.range (j + 1), h (u i).1) * p.x) +
          d ^ k * p.y - a * (∑ j ∈ Finset.range k, d ^ (k - 1 - j)) := by
  intro sys
  have haut : ∀ n : ℕ, sys.autNatPow n p = (aff2Aut a d hd)^[n] p := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [LinearControlSystem.autNatPow_succ, aff2LinearSystem_f₀, ihn,
        Function.iterate_succ_apply']
  rw [sys.traj_eq_traj_one_mul_autNatPow, haut]
  have hit := aff2Aut_iterate a d hd k p
  have h1 := aff2LinearSystem_traj_one (a := a) (hd := hd) (hU_comp := hU_comp)
    (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_pos)
    (hh0 := hh0) (hg0 := hg0) u
  have hrefl : ∑ j ∈ Finset.range k, d ^ (k - 1 - j) = ∑ j ∈ Finset.range k, d ^ j :=
    Finset.sum_range_reflect (fun j ↦ d ^ j) k
  dsimp only [sys] at h1 ⊢
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [Aff2.mul_x, Aff2.mul_y, h1.2.1, h1.2.2.1, hit.1, hit.2]
    simp only [Finset.range_one, Finset.prod_singleton, Nat.sub_self, Finset.sum_singleton,
      pow_zero, pow_one, Finset.range_zero, Finset.sum_empty]
    exact ⟨trivial, by ring⟩
  · have h2 := h1.2.2.2 k hk2
    rw [Aff2.mul_x, Aff2.mul_y, h2.1, h2.2, hit.1, hit.2, hrefl]
    refine ⟨rfl, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    rw [show m + 2 - 1 = m + 1 by omega, Finset.sum_range_succ, ← Finset.sum_mul]
    ring

/-- `Remark` (`main.tex:817-822`): when `h(u) = 1` for all `u ∈ U`, the first coordinate is
preserved along every trajectory (`φ(k, (x, y), u).x = x`). -/
theorem aff2LinearSystem_traj_of_h_eq_one (hh1 : ∀ u ∈ U, h u = 1)
    (k : ℕ) (p : Aff2) (u : ControlSeq U) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    (sys.traj k p u).x = p.x ∧
      (sys.traj k p u).y =
        (∑ j ∈ Finset.range k, d ^ (k - 1 - j) * ((a + g (u j).1) * p.x - a)) +
          d ^ k * p.y := by
  intro sys
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LinearControlSystem.traj_succ,
      aff2LinearSystem_f_x _ (u k).2, aff2LinearSystem_f_y, hh1 (u k).1 (u k).2, one_mul,
      ih.1, ih.2, Finset.sum_range_succ]
    refine ⟨rfl, ?_⟩
    have htail :
        d * ∑ x ∈ Finset.range k, d ^ (k - 1 - x) * ((a + g (u x).1) * p.x - a) =
          ∑ x ∈ Finset.range k, d ^ (k + 1 - 1 - x) * ((a + g (u x).1) * p.x - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ']; ring
    calc a * (p.x - 1) +
          d * ((∑ x ∈ Finset.range k, d ^ (k - 1 - x) * ((a + g (u x).1) * p.x - a)) +
            d ^ k * p.y) + g (u k).1 * p.x
        = (d * ∑ x ∈ Finset.range k, d ^ (k - 1 - x) * ((a + g (u x).1) * p.x - a)) +
            (a * (p.x - 1) + g (u k).1 * p.x) + d ^ (k + 1) * p.y := by ring
      _ = (∑ x ∈ Finset.range k, d ^ (k + 1 - 1 - x) * ((a + g (u x).1) * p.x - a)) +
            d ^ (k + 1 - 1 - k) * ((a + g (u k).1) * p.x - a) + d ^ (k + 1) * p.y := by
          rw [htail]; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]; ring

/-- `Remark` (`main.tex:821`): when `h(u) = 1` for all `u ∈ U`, `interior ℛ(p) = ∅` for every
`p : Aff2`, so the system is neither forward accessible nor controllable. -/
theorem aff2LinearSystem_not_isForwardAccessible_of_h_eq_one (hh1 : ∀ u ∈ U, h u = 1) :
    let sys := aff2LinearSystem a d hd hU_comp hU_nhds h g hh_cont hg_cont hh_pos hh0 hg0
    (∀ p : Aff2, interior (sys.reachable p) = ∅) ∧
      ¬ sys.IsForwardAccessible ∧ ¬ sys.IsControllable := by
  intro sys
  have hint : ∀ p : Aff2, interior (sys.reachable p) = ∅ := by
    intro p
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    have hsub : Aff2.toProd '' sys.reachable p ⊆ {w : ℝ × ℝ | w.1 = p.x} := by
      rintro _ ⟨z, hz, rfl⟩
      rw [sys.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hz
      obtain ⟨k, _, hzk⟩ := hz
      rw [DiscreteControlSystem.mem_reachableAt_iff] at hzk
      obtain ⟨u, hzu⟩ := hzk
      have htraj : sys.traj k p u = z := (sys.traj_def k p u).trans hzu
      rw [← htraj]
      exact (aff2LinearSystem_traj_of_h_eq_one (hd := hd) (hU_comp := hU_comp)
        (hU_nhds := hU_nhds) (hh_cont := hh_cont) (hg_cont := hg_cont) (hh_pos := hh_pos)
        (hh0 := hh0) (hg0 := hg0) hh1 k p u).1
    have hopen_int : IsOpen (Aff2.toProd '' interior (sys.reachable p)) :=
      Aff2.isOpenEmbedding_toProd.isOpenMap _ isOpen_interior
    have hnhds : {w : ℝ × ℝ | w.1 = p.x} ∈ 𝓝 (q.toProd) :=
      Filter.mem_of_superset (hopen_int.mem_nhds ⟨q, hq, rfl⟩)
        ((Set.image_mono interior_subset).trans hsub)
    have hq_eq : q.x = p.x := mem_of_mem_nhds hnhds
    have hcont : ContinuousAt (fun t : ℝ ↦ (q.x + t, q.y)) 0 :=
      (continuousAt_const.add continuousAt_id).prodMk continuousAt_const
    have hzero : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
      have h0 : (fun t : ℝ ↦ (q.x + t, q.y)) 0 = q.toProd := by simp
      filter_upwards [hcont.preimage_mem_nhds (h0 ▸ hnhds)] with t ht
      change q.x + t = p.x at ht
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hzero : ({0} : Set ℝ) ∈ 𝓝 (0 : ℝ))
    have hpt : ε / 2 = 0 := hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε)
    linarith
  refine ⟨hint, fun hfa ↦ ?_, fun hctrl ↦ ?_⟩
  · rw [sys.isForwardAccessible_def, DiscreteControlSystem.isForwardAccessible_def] at hfa
    obtain ⟨q, hq⟩ := hfa 1
    rw [← sys.reachable_def, hint 1] at hq; exact hq
  · rw [sys.isControllable_def, DiscreteControlSystem.isControllable_def] at hctrl
    have hne : (interior (sys.reachable 1)).Nonempty := by
      rw [sys.reachable_def, hctrl 1, interior_univ]; exact ⟨1, trivial⟩
    rw [hint 1] at hne; exact hne.ne_empty rfl

end SystemProperties

end Aff2Systems

end Papers.arxiv_2302_00145
