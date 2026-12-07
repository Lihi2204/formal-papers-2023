module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v2),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.CoveringDomain
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.GroupTheory.Solvable
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.Monodromy.Basic
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange
import TauCeti.Topology.Homotopy.Path

/-!
# Covering-Space Monodromy, Lasso Generation, and Non-Solvability

This module establishes the covering-space monodromy representation of $f(z) = z + e^z$ over
`RegularDomain` ($\mathbb{C} \setminus \{a_n : n \in \mathbb{Z}\}$) under standard Lean axioms:

1. **Canonical Monodromy Homomorphism & Transitivity (`solvability.tex:55, 84–124`)**:
   - `rootFiberEquiv` identifies `expAddMapCovering ⁻¹' {basePoint}` with `RootFiber`.
   - `analyticMonodromyHom` and `rootMonodromyGroup := analyticMonodromyHom.range`.
   - `instIsPretransitiveRootMonodromyGroup` proves transitivity of `rootMonodromyGroup` on
     `RootFiber`.
2. **Explicit Lasso Loop Monodromy (`solvability.tex:86–117`)**:
   - `lassoLoop n` travels along `approachPath n` to `critLoopBase n`, encircles `a_n` along
     `smallCritLoop n`, and returns along `(approachPath n).symm`.
   - `analyticMonodromyHom_lassoLoop` proves that its monodromy equals
     `rootTransposition (lassoRoot n)`, which is a swap (`isSwap_analyticMonodromyHom_lassoLoop`).
3. **Free-Square & Radial Homotopy, Full Finitary Symmetric Group, and Iterated Commutators
   (`solvability.tex:118–124`)**:
   - `homotopic_conj_of_freeSquare` and `tinyCirclePath_homotopic_conj_smallCritLoop` conjugate
     each `tinyCirclePath k` along the radial segment `critRadialSeg k` to `smallCritLoop k`.
   - Combining with `exists_starDomain_approach_closure_eq_top` yields
     `rootMonodromyGroup_eq_closure_isSwap`, `not_isSolvable_rootMonodromyGroup`, and
     `exists_iterCommWord_monodromy_ne`.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Real Set Topology

/-! ### 1. Free-Square Homotopy, Canonical Monodromy Homomorphism, and Transitivity -/

private theorem projIcc_zero_one_zero :
    Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 :=
  Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩

private theorem projIcc_zero_one_one :
    Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
  Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩

private theorem projIcc_zero_one_self (t : unitInterval) :
    Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t :=
  Set.projIcc_of_mem zero_le_one t.2

/-- Free-square homotopy: for any continuous square `H : C(I × I, X)` with bottom `p(t) = H(0, t)`,
top `q(t) = H(1, t)`, left `e₀(s) = H(s, 0)`, and right `e₁(s) = H(s, 1)`, `p` is homotopic
rel endpoints to `e₀ * q * e₁⁻¹`. -/
theorem homotopic_conj_of_freeSquare {X : Type*} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) :
    let p : Path (H (0, 0)) (H (0, 1)) :=
      { toFun := fun t => H (0, t)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl }
    let q : Path (H (1, 0)) (H (1, 1)) :=
      { toFun := fun t => H (1, t)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl }
    let e₀ : Path (H (0, 0)) (H (1, 0)) :=
      { toFun := fun s => H (s, 0)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := rfl
        target' := rfl }
    let e₁ : Path (H (0, 1)) (H (1, 1)) :=
      { toFun := fun s => H (s, 1)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := rfl
        target' := rfl }
    p.Homotopic (e₀.trans (q.trans e₁.symm)) := by
  intro p q e₀ e₁
  let f₁ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun tu => (Set.projIcc 0 1 zero_le_one (2 * (tu.2 : ℝ) * (tu.1 : ℝ)), 0)
  let f₂ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun tu => (tu.1, Set.projIcc 0 1 zero_le_one (4 * (tu.2 : ℝ) - 2))
  let f₃ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun tu => (Set.projIcc 0 1 zero_le_one ((4 - 4 * (tu.2 : ℝ)) * (tu.1 : ℝ)), 1)
  let G : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun tu => if (tu.2 : ℝ) ≤ 1 / 2 then f₁ tu else if (tu.2 : ℝ) ≤ 3 / 4 then f₂ tu else f₃ tu
  have hf₁ : Continuous f₁ :=
    (continuous_projIcc.comp (by fun_prop)).prodMk continuous_const
  have hf₂ : Continuous f₂ :=
    continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  have hf₃ : Continuous f₃ :=
    (continuous_projIcc.comp (by fun_prop)).prodMk continuous_const
  have h23 : Continuous (fun tu : unitInterval × unitInterval =>
      if (tu.2 : ℝ) ≤ 3 / 4 then f₂ tu else f₃ tu) := by
    refine Continuous.if_le hf₂ hf₃ (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun tu h => ?_)
    have hu : (tu.2 : ℝ) = 3 / 4 := h
    have h42 : (4 : ℝ) * (tu.2 : ℝ) - 2 = 1 := by rw [hu]; norm_num
    have h4t : (4 - 4 * (tu.2 : ℝ)) * (tu.1 : ℝ) = (tu.1 : ℝ) := by rw [hu]; ring
    dsimp only [f₂, f₃]
    rw [h42, h4t, projIcc_zero_one_one, projIcc_zero_one_self]
  have hG : Continuous G := by
    refine Continuous.if_le hf₁ h23 (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun tu h => ?_)
    have hu : (tu.2 : ℝ) = 1 / 2 := h
    have hle : (tu.2 : ℝ) ≤ 3 / 4 := by linarith
    have h2t : (2 : ℝ) * (tu.2 : ℝ) * (tu.1 : ℝ) = (tu.1 : ℝ) := by rw [hu]; ring
    have h42 : (4 : ℝ) * (tu.2 : ℝ) - 2 = 0 := by rw [hu]; norm_num
    dsimp only [f₁, f₂]
    rw [ite_eq_left_iff.mpr (fun hnot => absurd hle hnot), h2t, h42,
      projIcc_zero_one_self, projIcc_zero_one_zero]
  let K : unitInterval × unitInterval → X := H ∘ G
  have hcoe0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hcoe1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hK_left : ∀ t, K (t, 0) = H (0, 0) := fun t => by
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [K, G, Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun hnot => absurd h0 hnot)]
    dsimp only [f₁]
    rw [hcoe0, mul_zero, zero_mul, projIcc_zero_one_zero]
  have hK_right : ∀ t, K (t, 1) = H (0, 1) := fun t => by
    have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    have h2 : ¬ (((1 : unitInterval) : ℝ) ≤ 3 / 4) := by norm_num
    dsimp only [K, G, Function.comp_apply]
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h h2)]
    dsimp only [f₃]
    rw [hcoe1, mul_one, sub_self, zero_mul, projIcc_zero_one_zero]
  have hK_zero : ∀ s, K (0, s) =
      ((Path.refl (H (0, 0))).trans (p.trans (Path.refl (H (0, 1))))) s := fun s => by
    rw [Path.trans_apply]
    split_ifs with hs1
    · simp only [Path.refl_apply]
      dsimp only [K, G, Function.comp_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd hs1 h)]
      dsimp only [f₁]
      rw [hcoe0, mul_zero, projIcc_zero_one_zero]
    · rw [Path.trans_apply]
      have hs2_iff : 2 * (s : ℝ) - 1 ≤ 1 / 2 ↔ (s : ℝ) ≤ 3 / 4 := by
        constructor <;> intro h <;> linarith
      split_ifs with hs2
      · have hs2' : (s : ℝ) ≤ 3 / 4 := hs2_iff.mp hs2
        have hmem : 4 * (s : ℝ) - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hsub : Set.projIcc 0 1 zero_le_one (4 * (s : ℝ) - 2) =
            ⟨2 * (2 * (s : ℝ) - 1), by constructor <;> linarith⟩ := by
          rw [Set.projIcc_of_mem zero_le_one hmem]
          ext; ring
        dsimp only [K, G, Function.comp_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs1),
          ite_eq_left_iff.mpr (fun h => absurd hs2' h)]
        dsimp only [f₂, p]
        rw [hsub]
        rfl
      · have hs2' : ¬ ((s : ℝ) ≤ 3 / 4) := fun h => hs2 (hs2_iff.mpr h)
        simp only [Path.refl_apply]
        dsimp only [K, G, Function.comp_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs1),
          ite_eq_right_iff.mpr (fun h => absurd h hs2')]
        dsimp only [f₃]
        rw [hcoe0, mul_zero, projIcc_zero_one_zero]
  have hK_one : ∀ s, K (1, s) = (e₀.trans (q.trans e₁.symm)) s := fun s => by
    rw [Path.trans_apply]
    split_ifs with hs1
    · have hmem : 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.1], by linarith⟩
      have hsub : Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) * ((1 : unitInterval) : ℝ)) =
          ⟨2 * (s : ℝ), hmem⟩ := by
        rw [hcoe1, mul_one, Set.projIcc_of_mem zero_le_one hmem]
      dsimp only [K, G, Function.comp_apply]
      rw [ite_eq_left_iff.mpr (fun h => absurd hs1 h)]
      dsimp only [f₁, e₀]
      rw [hsub]
      rfl
    · rw [Path.trans_apply]
      have hs2_iff : 2 * (s : ℝ) - 1 ≤ 1 / 2 ↔ (s : ℝ) ≤ 3 / 4 := by
        constructor <;> intro h <;> linarith
      split_ifs with hs2
      · have hs2' : (s : ℝ) ≤ 3 / 4 := hs2_iff.mp hs2
        have hmem : 4 * (s : ℝ) - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hsub : Set.projIcc 0 1 zero_le_one (4 * (s : ℝ) - 2) =
            ⟨2 * (2 * (s : ℝ) - 1), by constructor <;> linarith⟩ := by
          rw [Set.projIcc_of_mem zero_le_one hmem]
          ext; ring
        dsimp only [K, G, Function.comp_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs1),
          ite_eq_left_iff.mpr (fun h => absurd hs2' h)]
        dsimp only [f₂, q]
        rw [hsub]
        rfl
      · have hs2' : ¬ ((s : ℝ) ≤ 3 / 4) := fun h => hs2 (hs2_iff.mpr h)
        have hmem : 4 - 4 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.2], by linarith⟩
        have hsub : Set.projIcc 0 1 zero_le_one
            ((4 - 4 * (s : ℝ)) * ((1 : unitInterval) : ℝ)) =
            unitInterval.symm ⟨2 * (2 * (s : ℝ) - 1) - 1,
              by constructor <;> linarith [s.2.2]⟩ := by
          rw [hcoe1, mul_one, Set.projIcc_of_mem zero_le_one hmem]
          ext
          rw [show ((unitInterval.symm ⟨2 * (2 * (s : ℝ) - 1) - 1,
            by constructor <;> linarith [s.2.2]⟩ : unitInterval) : ℝ) =
            1 - (2 * (2 * (s : ℝ) - 1) - 1) from rfl]
          ring
        dsimp only [K, G, Function.comp_apply]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hs1),
          ite_eq_right_iff.mpr (fun h => absurd h hs2')]
        dsimp only [f₃, e₁]
        rw [Path.symm_apply, hsub]
        rfl
  have hhom : ((Path.refl (H (0, 0))).trans (p.trans (Path.refl (H (0, 1))))).Homotopic
      (e₀.trans (q.trans e₁.symm)) :=
    Path.homotopic_of_continuous_square K (H.continuous.comp hG) hK_zero hK_one hK_left hK_right
  exact ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl p)).symm.trans hhom

/-- Canonical bijection between `expAddMapCovering ⁻¹' {basePoint}` and `RootFiber`. -/
noncomputable def rootFiberEquiv : (expAddMapCovering ⁻¹' {basePoint}) ≃ RootFiber where
  toFun e := ⟨e.1.1, by
    have h1 : expAddMapCovering e.1 = basePoint := Set.mem_preimage.mp e.2
    have h2 : (expAddMapCovering e.1 : ℂ) = (basePoint : ℂ) := congrArg Subtype.val h1
    rwa [expAddMapCovering_coe, basePoint_coe] at h2⟩
  invFun r := ⟨⟨r.1, by rw [Set.mem_preimage, r.2]; exact zero_mem_regularValues⟩, by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    exact Subtype.ext (by rw [expAddMapCovering_coe, basePoint_coe, r.2])⟩
  left_inv e := Subtype.ext (Subtype.ext rfl)
  right_inv r := Subtype.ext rfl

@[simp]
theorem rootFiberEquiv_coe (e : expAddMapCovering ⁻¹' {basePoint}) :
    (rootFiberEquiv e : ℂ) = e.1.1 := by rfl

@[simp]
theorem rootFiberEquiv_symm_coe (r : RootFiber) :
    ((rootFiberEquiv.symm r : expAddMapCovering ⁻¹' {basePoint}) : ℂ) = r.1 := by rfl

/-- Canonical covering-space monodromy homomorphism from $\pi_1(\mathrm{RegularDomain}, 0)$ into
`Equiv.Perm RootFiber`. -/
noncomputable def analyticMonodromyHom :
    FundamentalGroup RegularDomain basePoint →* Equiv.Perm RootFiber :=
  (Equiv.permCongrHom rootFiberEquiv).toMonoidHom.comp
    (isCoveringMap_expAddMapCovering.monodromyPerm basePoint)

theorem analyticMonodromyHom_apply (γ : FundamentalGroup RegularDomain basePoint) :
    analyticMonodromyHom γ =
      rootFiberEquiv.permCongr (isCoveringMap_expAddMapCovering.monodromyPerm basePoint γ) := by
  rfl

/-- The genuine analytic monodromy group of $f(z) = z + e^z$ over `RegularDomain` based at
`basePoint = 0`. -/
noncomputable def rootMonodromyGroup : Subgroup (Equiv.Perm RootFiber) :=
  analyticMonodromyHom.range

theorem rootMonodromyGroup_def :
    rootMonodromyGroup = analyticMonodromyHom.range := by rfl

/-- `rootMonodromyGroup` acts transitively on `RootFiber`. -/
instance instIsPretransitiveRootMonodromyGroup :
    MulAction.IsPretransitive rootMonodromyGroup RootFiber := by
  let _ := isCoveringMap_expAddMapCovering.fundamentalGroupMulAction basePoint
  have hpre : MulAction.IsPretransitive
      (FundamentalGroup RegularDomain basePoint) (expAddMapCovering ⁻¹' {basePoint}) :=
    isCoveringMap_expAddMapCovering.monodromy_isPretransitive basePoint
  refine ⟨fun u v => ?_⟩
  rcases hpre.exists_smul_eq (rootFiberEquiv.symm u) (rootFiberEquiv.symm v) with ⟨γ, hγ⟩
  refine ⟨⟨analyticMonodromyHom γ, ⟨γ, rfl⟩⟩, ?_⟩
  change analyticMonodromyHom γ u = v
  rw [analyticMonodromyHom_apply, Equiv.permCongr_apply]
  have hact : isCoveringMap_expAddMapCovering.monodromyPerm basePoint γ (rootFiberEquiv.symm u) =
      rootFiberEquiv.symm v := hγ
  rw [hact, Equiv.apply_symm_apply]

/-! ### 2. Explicit Lasso Loop Monodromy Equals `rootTransposition` -/

/-- Basepoint `a_2(n, s_*) = a_n - \delta_b` of the small circle around the $n$-th critical
value. -/
noncomputable def critLoopBase (n : ℤ) : RegularDomain :=
  ⟨aPathSecond n branchNegParam, aPathSecond_branchNegParam_mem_regularValues n⟩

@[simp]
theorem critLoopBase_coe (n : ℤ) :
    (critLoopBase n : ℂ) = aPathSecond n branchNegParam := by rfl

/-- Small counterclockwise loop around the $n$-th critical value $a_n$ based at `critLoopBase n`. -/
noncomputable def smallCritLoop (n : ℤ) : Path (critLoopBase n) (critLoopBase n) where
  toFun t := ⟨smallCritCircle n t, smallCritCircle_mem_regularValues n t⟩
  continuous_toFun :=
    ((continuous_smallCritCircle n).comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (smallCritCircle_zero n)
  target' := Subtype.ext (smallCritCircle_one n)

@[simp]
theorem smallCritLoop_coe (n : ℤ) (t : unitInterval) :
    (smallCritLoop n t : ℂ) = smallCritCircle n t := by rfl

/-- Midpoint `a_1(y_n)` on `RegularDomain` joining `approachPathFirst n` and
`approachPathSecond n`. -/
noncomputable def approachMidPoint (n : ℤ) : RegularDomain :=
  ⟨aPathFirst (critIm n), by
    rw [mem_regularValues_iff]
    exact aPathFirst_ne_criticalValue (critIm n)⟩

@[simp]
theorem approachMidPoint_coe (n : ℤ) :
    (approachMidPoint n : ℂ) = aPathFirst (critIm n) := by rfl

/-- First segment of the approach path from `basePoint = 0` to `a_1(y_n)`. -/
noncomputable def approachPathFirst (n : ℤ) : Path basePoint (approachMidPoint n) where
  toFun t := ⟨aPathFirst ((t : ℝ) * critIm n), by
    rw [mem_regularValues_iff]
    exact aPathFirst_ne_criticalValue ((t : ℝ) * critIm n)⟩
  continuous_toFun :=
    (continuous_aPathFirst.comp (continuous_subtype_val.mul continuous_const)).subtype_mk _
  source' := Subtype.ext (by simp [basePoint_coe])
  target' := Subtype.ext (by simp)

@[simp]
theorem approachPathFirst_coe (n : ℤ) (t : unitInterval) :
    (approachPathFirst n t : ℂ) = aPathFirst ((t : ℝ) * critIm n) := by rfl

private theorem convexComb_realRoot_branchNegParam_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * realRoot + t * branchNegParam < 0 := by
  have h1 : (1 - t) * realRoot ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (le_of_lt realRoot_neg)
  have h2 : t * branchNegParam ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_lt branchNegParam_neg)
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · linarith [realRoot_neg]
  · have h2' : t * branchNegParam < 0 := mul_neg_of_pos_of_neg ht0' branchNegParam_neg
    linarith

/-- Second segment of the approach path from `a_1(y_n)` horizontally to `critLoopBase n`. -/
noncomputable def approachPathSecond (n : ℤ) : Path (approachMidPoint n) (critLoopBase n) where
  toFun t := ⟨aPathSecond n ((1 - (t : ℝ)) * realRoot + (t : ℝ) * branchNegParam), by
    rw [mem_regularValues_iff]
    intro k
    exact aPathSecond_ne_criticalValue n k
      (ne_of_lt (convexComb_realRoot_branchNegParam_neg t.2.1 t.2.2))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_aPathSecond n).comp ?_
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

@[simp]
theorem approachPathSecond_coe (n : ℤ) (t : unitInterval) :
    (approachPathSecond n t : ℂ) =
      aPathSecond n ((1 - (t : ℝ)) * realRoot + (t : ℝ) * branchNegParam) := by rfl

/-- Full approach path in `RegularDomain` from `basePoint = 0` to `critLoopBase n`. -/
noncomputable def approachPath (n : ℤ) : Path basePoint (critLoopBase n) :=
  (approachPathFirst n).trans (approachPathSecond n)

/-- Lasso loop at `basePoint = 0` approaching `criticalValue n`, encircling it along
`smallCritLoop n`, and returning along `(approachPath n).symm`. -/
noncomputable def lassoLoop (n : ℤ) : Path basePoint basePoint :=
  (approachPath n).trans ((smallCritLoop n).trans (approachPath n).symm)

/-- Incoming root branch `z_2(n, s_*)` in `RegularPreimage`. -/
noncomputable def zIncoming (n : ℤ) : RegularPreimage :=
  ⟨zPathSecond n branchNegParam, zPathSecond_branchNegParam_mem n⟩

@[simp]
theorem zIncoming_coe (n : ℤ) : (zIncoming n : ℂ) = zPathSecond n branchNegParam := by rfl

/-- Merging partner root branch `z_2(n, \tilde{s}_*)` in `RegularPreimage`. -/
noncomputable def zPartner (n : ℤ) : RegularPreimage :=
  ⟨zPartnerBranch n branchNegParam, zPartnerBranch_branchNegParam_mem n⟩

@[simp]
theorem zPartner_coe (n : ℤ) : (zPartner n : ℂ) = zPartnerBranch n branchNegParam := by rfl

private theorem zIncoming_fiber (n : ℤ) :
    zIncoming n ∈ expAddMapCovering ⁻¹' {critLoopBase n} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact Subtype.ext (by
    rw [expAddMapCovering_coe, critLoopBase_coe, zIncoming_coe, aPathSecond_apply])

private theorem zPartner_fiber (n : ℤ) :
    zPartner n ∈ expAddMapCovering ⁻¹' {critLoopBase n} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact Subtype.ext (by
    rw [expAddMapCovering_coe, critLoopBase_coe, zPartner_coe]
    exact expAddMap_zPartnerBranch n branchNegParam_neg)

private theorem zIncoming_ne_zPartner (n : ℤ) : zIncoming n ≠ zPartner n := by
  intro h
  exact (zPartnerBranch_ne_zPathSecond n branchNegParam_neg) (congrArg Subtype.val h).symm

private theorem monodromy_smallCritLoop (n : ℤ) :
    isCoveringMap_expAddMapCovering.monodromyPerm (critLoopBase n)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (smallCritLoop n))) =
      Equiv.swap ⟨zIncoming n, zIncoming_fiber n⟩ ⟨zPartner n, zPartner_fiber n⟩ := by
  classical
  rcases exists_smallCritCircle_lift_swap n with
    ⟨Γ_fwd, Γ_bwd, hf_fwd, h0_fwd, h1_fwd, hf_bwd, h0_bwd, h1_bwd⟩
  ext e
  rw [IsCoveringMap.coe_monodromyPerm]
  by_cases h1 : e = ⟨zIncoming n, zIncoming_fiber n⟩
  · subst h1
    rw [Equiv.swap_apply_left]
    have hmon := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
      (γ := smallCritLoop n) (e := ⟨zIncoming n, zIncoming_fiber n⟩) (Γ := Γ_fwd)
      (funext fun t => Subtype.ext (hf_fwd t)) (Subtype.ext h0_fwd)
    exact (congrArg Subtype.val hmon).trans (h1_fwd.trans (zPartner_coe n).symm)
  · by_cases h2 : e = ⟨zPartner n, zPartner_fiber n⟩
    · subst h2
      rw [Equiv.swap_apply_right]
      have hmon := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
        (γ := smallCritLoop n) (e := ⟨zPartner n, zPartner_fiber n⟩) (Γ := Γ_bwd)
        (funext fun t => Subtype.ext (hf_bwd t)) (Subtype.ext h0_bwd)
      exact (congrArg Subtype.val hmon).trans (h1_bwd.trans (zIncoming_coe n).symm)
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hz_eq : expAddMap e.1.1 = aPathSecond n branchNegParam := by
        have hmem : expAddMapCovering e.1 = critLoopBase n := Set.mem_preimage.mp e.2
        have hval := congrArg Subtype.val hmem
        rwa [expAddMapCovering_coe, critLoopBase_coe] at hval
      have hne₁ : e.1.1 ≠ zPathSecond n branchNegParam :=
        fun h => h1 (Subtype.ext (Subtype.ext h))
      have hne₂ : e.1.1 ≠ zPartnerBranch n branchNegParam :=
        fun h => h2 (Subtype.ext (Subtype.ext h))
      rcases smallCritCircle_lift_fixed_of_ne n e.1 hz_eq hne₁ hne₂ with
        ⟨Γ_fix, hf_fix, h0_fix, h1_fix⟩
      have hmon := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
        (γ := smallCritLoop n) (e := e) (Γ := Γ_fix)
        (funext fun t => Subtype.ext (hf_fix t)) h0_fix
      exact congrArg Subtype.val (hmon.trans h1_fix)

private theorem monodromy_approachPath (n : ℤ) :
    isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (approachPath n)) (rootFiberEquiv.symm realRootElem) =
      ⟨zIncoming n, zIncoming_fiber n⟩ := by
  have hz1_mem : ∀ t : unitInterval,
      zPathFirst ((t : ℝ) * critIm n) ∈ expAddMap ⁻¹' RegularValues := fun t => by
    change expAddMap (zPathFirst ((t : ℝ) * critIm n)) ∈ RegularValues
    rw [← aPathFirst_apply, mem_regularValues_iff]
    exact aPathFirst_ne_criticalValue ((t : ℝ) * critIm n)
  let Γ₁ : C(unitInterval, RegularPreimage) :=
    ⟨fun t => ⟨zPathFirst ((t : ℝ) * critIm n), hz1_mem t⟩,
      (continuous_zPathFirst.comp (continuous_subtype_val.mul continuous_const)).subtype_mk _⟩
  have hz2_mem : ∀ t : unitInterval,
      zPathSecond n ((1 - (t : ℝ)) * realRoot + (t : ℝ) * branchNegParam) ∈
        expAddMap ⁻¹' RegularValues := fun t => by
    change expAddMap (zPathSecond n ((1 - (t : ℝ)) * realRoot + (t : ℝ) * branchNegParam)) ∈
      RegularValues
    rw [← aPathSecond_apply, mem_regularValues_iff]
    intro k
    exact aPathSecond_ne_criticalValue n k
      (ne_of_lt (convexComb_realRoot_branchNegParam_neg t.2.1 t.2.2))
  let Γ₂ : C(unitInterval, RegularPreimage) :=
    ⟨fun t => ⟨zPathSecond n ((1 - (t : ℝ)) * realRoot + (t : ℝ) * branchNegParam), hz2_mem t⟩,
      ((continuous_zPathSecond n).comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const))).subtype_mk _⟩
  let zMid : RegularPreimage := ⟨zPathFirst (critIm n), by
    have h := hz1_mem 1
    simpa using h⟩
  have hmid_fib : zMid ∈ expAddMapCovering ⁻¹' {approachMidPoint n} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    exact Subtype.ext (by
      rw [expAddMapCovering_coe, approachMidPoint_coe, aPathFirst_apply])
  have hmon₁ : isCoveringMap_expAddMapCovering.monodromy
      (Path.Homotopic.Quotient.mk (approachPathFirst n)) (rootFiberEquiv.symm realRootElem) =
      ⟨zMid, hmid_fib⟩ := by
    have h := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
      (γ := approachPathFirst n) (e := rootFiberEquiv.symm realRootElem) (Γ := Γ₁)
      (funext fun t => Subtype.ext (by
        dsimp only [Γ₁]
        rw [Function.comp_apply, expAddMapCovering_coe, approachPathFirst_coe, aPathFirst_apply]
        rfl))
      (Subtype.ext (by simp [Γ₁, zPathFirst_zero]))
    exact Subtype.ext (h.trans (Subtype.ext (by simp [Γ₁, zMid])))
  have hmon₂ : isCoveringMap_expAddMapCovering.monodromy
      (Path.Homotopic.Quotient.mk (approachPathSecond n)) ⟨zMid, hmid_fib⟩ =
      ⟨zIncoming n, zIncoming_fiber n⟩ := by
    have h := isCoveringMap_expAddMapCovering.monodromy_eq_apply_one
      (γ := approachPathSecond n) (e := ⟨zMid, hmid_fib⟩) (Γ := Γ₂)
      (funext fun t => Subtype.ext (by
        dsimp only [Γ₂]
        rw [Function.comp_apply, expAddMapCovering_coe, approachPathSecond_coe, aPathSecond_apply]
        rfl))
      (Subtype.ext (by simp [Γ₂, zMid]))
    exact Subtype.ext (h.trans (Subtype.ext (by simp [Γ₂])))
  rw [approachPath, Path.Homotopic.Quotient.mk_trans,
    isCoveringMap_expAddMapCovering.monodromy_trans_apply, hmon₁, hmon₂]

/-- The partner root in `RootFiber` obtained by transporting `zPartner n` back along
`approachPath n` to `basePoint = 0`. -/
noncomputable def lassoRoot (n : ℤ) : RootFiber :=
  rootFiberEquiv
    ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk (approachPath n))).symm
      ⟨zPartner n, zPartner_fiber n⟩)

private theorem permCongr_trans_apply {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ)
    (p : Equiv.Perm α) :
    e₂.permCongr (e₁.permCongr p) = (e₁.trans e₂).permCongr p := by
  ext x; simp [Equiv.permCongr_apply]

private theorem permCongr_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) :
    e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext x
  rw [Equiv.permCongr_apply]
  by_cases ha : x = e a
  · subst ha; simp
  · by_cases hb : x = e b
    · subst hb
      rw [Equiv.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have ha' : e.symm x ≠ a := fun h => ha (by rw [← h, Equiv.apply_symm_apply])
      have hb' : e.symm x ≠ b := fun h => hb (by rw [← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne ha' hb', Equiv.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne ha hb]

/-- **Lasso Loop Monodromy Theorem (`solvability.tex:86–117`)**:
The covering monodromy of `lassoLoop n` on `RootFiber` equals `rootTransposition (lassoRoot n)`. -/
theorem analyticMonodromyHom_lassoLoop (n : ℤ) :
    analyticMonodromyHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lassoLoop n))) =
      rootTransposition (lassoRoot n) := by
  classical
  have hfrom : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lassoLoop n)) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (approachPath n)).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (smallCritLoop n))) := by
    ext
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    rfl
  let eApp := TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
    (Path.Homotopic.Quotient.mk (approachPath n))
  rw [analyticMonodromyHom_apply, hfrom,
    isCoveringMap_expAddMapCovering.monodromyPerm_fundamentalGroupMulEquivOfPath_symm,
    monodromy_smallCritLoop, permCongr_trans_apply, permCongr_swap]
  have h1 : (eApp.symm.trans rootFiberEquiv) ⟨zIncoming n, zIncoming_fiber n⟩ = realRootElem := by
    simp only [Equiv.trans_apply]
    have hinv : eApp.symm ⟨zIncoming n, zIncoming_fiber n⟩ = rootFiberEquiv.symm realRootElem := by
      rw [Equiv.symm_apply_eq, TauCeti.coveringFiberEquiv_apply]
      exact (monodromy_approachPath n).symm
    rw [hinv, Equiv.apply_symm_apply]
  have h2 : (eApp.symm.trans rootFiberEquiv) ⟨zPartner n, zPartner_fiber n⟩ = lassoRoot n := by
    rfl
  rw [h1, h2]
  ext x
  rw [rootTransposition_def]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem rootTransposition_lassoRoot_mem_rootMonodromyGroup (n : ℤ) :
    rootTransposition (lassoRoot n) ∈ rootMonodromyGroup :=
  ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lassoLoop n)),
    analyticMonodromyHom_lassoLoop n⟩

/-- Each lasso loop induces a genuine transposition (`IsSwap`) on `RootFiber`. -/
theorem isSwap_analyticMonodromyHom_lassoLoop (n : ℤ) :
    (analyticMonodromyHom
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lassoLoop n)))).IsSwap := by
  rw [analyticMonodromyHom_lassoLoop]
  refine ⟨realRootElem, lassoRoot n, ?_, ?_⟩
  · intro h
    have h1 : (TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk (approachPath n))).symm ⟨zPartner n, zPartner_fiber n⟩ =
        rootFiberEquiv.symm realRootElem := by
      rw [h, lassoRoot, Equiv.symm_apply_apply]
    have h2 := congrArg (TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk (approachPath n))) h1
    rw [Equiv.apply_symm_apply, TauCeti.coveringFiberEquiv_apply, monodromy_approachPath] at h2
    exact zIncoming_ne_zPartner n (congrArg Subtype.val h2).symm
  · ext x
    rw [rootTransposition_def]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all

/-! ### 3. Radial Circle Homotopy, Symmetric Group Generation, and Non-Solvability -/

private theorem two_pi_le_dist_criticalValue {m n : ℤ} (hmn : m ≠ n) :
    2 * Real.pi ≤ dist (criticalValue m) (criticalValue n) := by
  have him : |critIm m - critIm n| ≤ dist (criticalValue m) (criticalValue n) := by
    rw [Complex.dist_eq]
    simpa [criticalValue_im] using Complex.abs_im_le_norm (criticalValue m - criticalValue n)
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
  have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by simpa [Int.cast_abs] using hcast
  have hdiff : |critIm m - critIm n| = 2 * Real.pi * |(m : ℝ) - (n : ℝ)| := by
    rw [show critIm m - critIm n = 2 * Real.pi * ((m : ℝ) - (n : ℝ)) by simp [critIm_apply]; ring,
      abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_pos]

private noncomputable def radFun (k : ℤ) (s : ℝ) : ℝ :=
  (1 - s) * tinyRadius k + s * branchDelta

private theorem radFun_pos (k : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < radFun k s := by
  rw [radFun]
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · simpa using tinyRadius_pos k
  · have h1 : 0 ≤ (1 - s) * tinyRadius k :=
      mul_nonneg (sub_nonneg.mpr hs1) (le_of_lt (tinyRadius_pos k))
    have h2 : 0 < s * branchDelta := mul_pos hs0' branchDelta_pos
    linarith

private theorem radFun_lt_two_pi (k : ℤ) {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    radFun k s < 2 * Real.pi := by
  rw [radFun]
  have hs1' : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hle : (1 - s) * tinyRadius k + s * branchDelta ≤
      (1 - s) * branchDelta + s * branchDelta := by
    gcongr
    exact le_of_lt (tinyRadius_lt_branchDelta k)
  have hbd : (1 - s) * branchDelta + s * branchDelta = branchDelta := by ring
  linarith [branchDelta_lt_pi, Real.pi_pos]

private noncomputable def radialSquareFun (k : ℤ) (p : unitInterval × unitInterval) : ℂ :=
  criticalValue k -
    (radFun k (p.1 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * (p.2 : ℝ) : ℝ) * Complex.I)

private theorem radialSquareFun_mem_regularValues (k : ℤ) (p : unitInterval × unitInterval) :
    radialSquareFun k p ∈ RegularValues := by
  rw [mem_regularValues_iff]
  intro m hm
  have hdist_k : dist (radialSquareFun k p) (criticalValue k) = radFun k (p.1 : ℝ) := by
    rw [radialSquareFun, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (radFun_pos k p.1.2.1 p.1.2.2),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hmk : m = k
  · subst hmk
    rw [hm, dist_self] at hdist_k
    linarith [radFun_pos m p.1.2.1 p.1.2.2]
  · have hsep := two_pi_le_dist_criticalValue hmk
    have htri := dist_triangle (criticalValue m) (radialSquareFun k p) (criticalValue k)
    rw [hdist_k, hm, dist_self, zero_add] at htri
    linarith [radFun_lt_two_pi k p.1.2.1 p.1.2.2]

/-- Radial segment in `RegularDomain` from `tinyBaseDom k` to `critLoopBase k`. -/
noncomputable def critRadialSeg (k : ℤ) : Path (tinyBaseDom k) (critLoopBase k) where
  toFun s := ⟨radialSquareFun k (s, 0), radialSquareFun_mem_regularValues k (s, 0)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold radialSquareFun radFun
    fun_prop
  source' := Subtype.ext (by
    rw [tinyBaseDom_coe, tinyBase_def]
    simp [radialSquareFun, radFun])
  target' := Subtype.ext (by
    rw [critLoopBase_coe, aPathSecond_branchNegParam]
    simp [radialSquareFun, radFun])

private theorem homotopic_conj_of_cast {X : Type*} [TopologicalSpace X]
    {a₀₀ a₀₁ a₁₀ a₁₁ b₀ b₁ : X}
    (h00 : a₀₀ = b₀) (h01 : a₀₁ = b₀) (h10 : a₁₀ = b₁) (h11 : a₁₁ = b₁)
    {p : Path b₀ b₀} {q : Path b₁ b₁} {e : Path b₀ b₁}
    (h : (p.cast h00 h01).Homotopic
      ((e.cast h00 h10).trans
        ((q.cast h10 h11).trans (e.cast h01 h11).symm))) :
    p.Homotopic (e.trans (q.trans e.symm)) := by
  subst h00 h01 h10 h11
  simpa using h

/-- Radial circle homotopy: `tinyCirclePath k` is homotopic rel endpoints to
`critRadialSeg k * smallCritLoop k * (critRadialSeg k)⁻¹`. -/
theorem tinyCirclePath_homotopic_conj_smallCritLoop (k : ℤ) :
    (tinyCirclePath k).Homotopic
      ((critRadialSeg k).trans ((smallCritLoop k).trans (critRadialSeg k).symm)) := by
  let H : C(unitInterval × unitInterval, RegularDomain) :=
    ⟨fun p => ⟨radialSquareFun k p, radialSquareFun_mem_regularValues k p⟩,
      Continuous.subtype_mk (by unfold radialSquareFun radFun; fun_prop) _⟩
  have hsq := homotopic_conj_of_freeSquare H
  let pH : Path (H (0, 0)) (H (0, 1)) :=
    { toFun := fun t => H (0, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  let qH : Path (H (1, 0)) (H (1, 1)) :=
    { toFun := fun t => H (1, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  let e₀H : Path (H (0, 0)) (H (1, 0)) :=
    { toFun := fun s => H (s, 0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := rfl }
  let e₁H : Path (H (0, 1)) (H (1, 1)) :=
    { toFun := fun s => H (s, 1)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := rfl
      target' := rfl }
  have h00 : H (0, 0) = tinyBaseDom k := Subtype.ext (by
    rw [tinyBaseDom_coe, tinyBase_def]
    simp [H, radialSquareFun, radFun])
  have h01 : H (0, 1) = tinyBaseDom k := Subtype.ext (by
    rw [tinyBaseDom_coe, tinyBase_def]
    simp [H, radialSquareFun, radFun, Complex.exp_two_pi_mul_I])
  have h10 : H (1, 0) = critLoopBase k := Subtype.ext (by
    rw [critLoopBase_coe, aPathSecond_branchNegParam]
    simp [H, radialSquareFun, radFun])
  have h11 : H (1, 1) = critLoopBase k := Subtype.ext (by
    rw [critLoopBase_coe, aPathSecond_branchNegParam]
    simp [H, radialSquareFun, radFun, Complex.exp_two_pi_mul_I])
  have hp_eq : pH = (tinyCirclePath k).cast h00 h01 := by
    ext t
    change (H (0, t) : ℂ) = (tinyCirclePath k t : ℂ)
    rw [tinyCirclePath_coe, tinyCircleFun_def]
    simp [H, radialSquareFun, radFun]
  have hq_eq : qH = (smallCritLoop k).cast h10 h11 := by
    ext t
    change (H (1, t) : ℂ) = (smallCritLoop k t : ℂ)
    rw [smallCritLoop_coe, smallCritCircle_def]
    simp [H, radialSquareFun, radFun]
  have he₀_eq : e₀H = (critRadialSeg k).cast h00 h10 := by
    ext s; rfl
  have he₁_eq : e₁H = (critRadialSeg k).cast h01 h11 := by
    ext s
    change (H (s, 1) : ℂ) = (critRadialSeg k s : ℂ)
    simp [H, radialSquareFun, critRadialSeg, Complex.exp_two_pi_mul_I]
  change pH.Homotopic (e₀H.trans (qH.trans e₁H.symm)) at hsq
  rw [hp_eq, hq_eq, he₀_eq, he₁_eq] at hsq
  exact homotopic_conj_of_cast h00 h01 h10 h11 hsq

private theorem isSwap_conj {α : Type*} [DecidableEq α] (τ ρ : Equiv.Perm α) (hρ : ρ.IsSwap) :
    (τ * ρ * τ⁻¹).IsSwap := by
  rcases hρ with ⟨u, v, huv, rfl⟩
  refine ⟨τ u, τ v, τ.injective.ne huv, ?_⟩
  rw [← permCongr_swap]
  ext x
  rfl

private theorem swap_realRootElem_mem_of_closure_isSwap
    {S : Set (Equiv.Perm RootFiber)} (hS : ∀ s ∈ S, s.IsSwap)
    {g : Equiv.Perm RootFiber} (hg : g ∈ Subgroup.closure S) :
    Equiv.swap realRootElem (g realRootElem) ∈ Subgroup.closure S := by
  induction hg using Subgroup.closure_induction with
  | mem s hs =>
    rcases hS s hs with ⟨u, v, _, rfl⟩
    by_cases hu : realRootElem = u
    · subst hu
      rw [Equiv.swap_apply_left]
      exact Subgroup.subset_closure hs
    · by_cases hv : realRootElem = v
      · subst hv
        rw [Equiv.swap_apply_right, Equiv.swap_comm]
        exact Subgroup.subset_closure hs
      · rw [Equiv.swap_apply_of_ne_of_ne hu hv, Equiv.swap_self]
        exact Subgroup.one_mem _
  | one =>
    rw [Equiv.Perm.coe_one, id_eq, Equiv.swap_self]
    exact Subgroup.one_mem _
  | mul g₁ g₂ hg₁ _ ih₁ ih₂ =>
    have hconj : Equiv.swap (g₁ realRootElem) (g₁ (g₂ realRootElem)) ∈ Subgroup.closure S := by
      have heq : Equiv.swap (g₁ realRootElem) (g₁ (g₂ realRootElem)) =
          g₁ * Equiv.swap realRootElem (g₂ realRootElem) * g₁⁻¹ := by
        rw [← permCongr_swap]
        ext x
        rfl
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₁ ih₂) (Subgroup.inv_mem _ hg₁)
    exact SubmonoidClass.swap_mem_trans (Subgroup.closure S) ih₁ hconj
  | inv g hg ih =>
    have heq : Equiv.swap realRootElem (g⁻¹ realRootElem) =
        g⁻¹ * Equiv.swap realRootElem (g realRootElem) * (g⁻¹)⁻¹ := by
      have hgg : g⁻¹ (g realRootElem) = realRootElem := g.left_inv realRootElem
      rw [Equiv.swap_comm realRootElem (g⁻¹ realRootElem)]
      nth_rw 2 [← hgg]
      rw [← permCongr_swap]
      ext x
      rfl
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) ih)
      (Subgroup.inv_mem _ (Subgroup.inv_mem _ hg))

/-- **Main Monodromy Generation Theorem (`solvability.tex:118–123`)**:
`rootMonodromyGroup` equals the full finitary symmetric group
`Subgroup.closure {ρ : Equiv.Perm RootFiber | ρ.IsSwap}` on `RootFiber`. -/
theorem rootMonodromyGroup_eq_closure_isSwap :
    rootMonodromyGroup = Subgroup.closure {ρ : Equiv.Perm RootFiber | ρ.IsSwap} := by
  rcases exists_starDomain_approach_closure_eq_top with ⟨α, _, hα_top⟩
  let γLoop : ℤ → Path basePoint basePoint :=
    fun k => (α k).trans ((tinyCirclePath k).trans (α k).symm)
  let S : Set (Equiv.Perm RootFiber) :=
    Set.range fun k : ℤ =>
      analyticMonodromyHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γLoop k)))
  have hS_gen : rootMonodromyGroup = Subgroup.closure S := by
    rw [rootMonodromyGroup_def, MonoidHom.range_eq_map, ← hα_top, MonoidHom.map_closure]
    congr 1
    ext ρ
    simp [S, γLoop]
  have hS_swap : ∀ s ∈ S, s.IsSwap := by
    rintro _ ⟨k, rfl⟩
    let q : Path basePoint basePoint :=
      ((α k).trans (critRadialSeg k)).trans (approachPath k).symm
    have hq_mk : Path.Homotopic.Quotient.mk (γLoop k) =
        Path.Homotopic.Quotient.mk (q.trans ((lassoLoop k).trans q.symm)) := by
      have hrad : Path.Homotopic.Quotient.mk (tinyCirclePath k) =
          Path.Homotopic.Quotient.mk
            ((critRadialSeg k).trans ((smallCritLoop k).trans (critRadialSeg k).symm)) :=
        Path.Homotopic.Quotient.eq.mpr (tinyCirclePath_homotopic_conj_smallCritLoop k)
      have hq_symm : q.symm =
          (approachPath k).trans ((critRadialSeg k).symm.trans (α k).symm) := by
        dsimp only [q]
        rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]
      dsimp only [γLoop, lassoLoop]
      rw [hq_symm]
      dsimp only [q]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hrad]
      set a := Path.Homotopic.Quotient.mk (α k)
      set r := Path.Homotopic.Quotient.mk (critRadialSeg k)
      set p := Path.Homotopic.Quotient.mk (approachPath k)
      set c := Path.Homotopic.Quotient.mk (smallCritLoop k)
      rw [Path.Homotopic.Quotient.trans_assoc (a.trans r) p.symm _,
        Path.Homotopic.Quotient.trans_assoc p (c.trans p.symm) _,
        ← Path.Homotopic.Quotient.trans_assoc p.symm p _,
        Path.Homotopic.Quotient.symm_trans p, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_assoc c p.symm _,
        ← Path.Homotopic.Quotient.trans_assoc p.symm p _,
        Path.Homotopic.Quotient.symm_trans p, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_assoc a r _,
        Path.Homotopic.Quotient.trans_assoc r (c.trans r.symm) a.symm,
        Path.Homotopic.Quotient.trans_assoc c r.symm a.symm]
    have hfrom : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γLoop k)) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))⁻¹ *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lassoLoop k)) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
      ext
      exact hq_mk
    dsimp only
    rw [hfrom, map_mul, map_mul, map_inv]
    nth_rw 2 [← inv_inv (analyticMonodromyHom
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))]
    exact isSwap_conj _ _ (isSwap_analyticMonodromyHom_lassoLoop k)
  have hle1 : Subgroup.closure S ≤ Subgroup.closure {ρ : Equiv.Perm RootFiber | ρ.IsSwap} :=
    (Subgroup.closure_le _).mpr (fun s hs => Subgroup.subset_closure (hS_swap s hs))
  apply le_antisymm
  · rw [hS_gen]
    exact hle1
  · rw [Subgroup.closure_le]
    rintro ρ ⟨u, v, _, rfl⟩
    have htrans_mem : ∀ r : RootFiber, rootTransposition r ∈ rootMonodromyGroup := by
      intro r
      rcases MulAction.exists_smul_eq rootMonodromyGroup realRootElem r with ⟨⟨g, hg⟩, hgr⟩
      have hact : g realRootElem = r := hgr
      rw [hS_gen] at hg
      have hsw := swap_realRootElem_mem_of_closure_isSwap hS_swap hg
      rw [hact, ← hS_gen] at hsw
      have heq : rootTransposition r = Equiv.swap realRootElem r := by
        ext x
        rw [rootTransposition_def]
        simp only [Equiv.swap_apply_def]
        split_ifs <;> simp_all
      rw [heq]
      exact hsw
    have hmem := swap_mem_of_rootTransposition_mem htrans_mem u v
    have heq : Equiv.swap u v =
        @Equiv.swap RootFiber (Classical.typeDecidableEq RootFiber) u v := by
      ext x
      simp only [Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [heq]
    exact hmem

theorem swap_mem_rootMonodromyGroup (u v : RootFiber) :
    Equiv.swap u v ∈ rootMonodromyGroup := by
  rw [rootMonodromyGroup_eq_closure_isSwap]
  by_cases huv : u = v
  · subst huv; rw [Equiv.swap_self]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨u, v, huv, rfl⟩

private noncomputable def fin5ToRootFiber : Fin 5 ↪ RootFiber :=
  ⟨fun i => stripRoot i.val, fun _ _ h => Fin.ext (stripRoot_injective h)⟩

private theorem viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (i j : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap i j) = Equiv.swap (ι i) (ι j) := by
  ext x
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range ι
  · rcases hx with ⟨k, rfl⟩
    rw [Equiv.Perm.viaEmbedding_apply, ι.injective.swap_apply]
  · rw [(Equiv.swap i j).viaEmbedding_apply_of_notMem ι x hx]
    have hxi : x ≠ ι i := fun h => hx ⟨i, h.symm⟩
    have hxj : x ≠ ι j := fun h => hx ⟨j, h.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- **Non-Solvability of the Genuine Analytic Monodromy Group (`solvability.tex:123`)**:
`rootMonodromyGroup` contains an embedded copy of $S_5$ and is not solvable. -/
theorem not_isSolvable_rootMonodromyGroup : ¬ Group.IsSolvable rootMonodromyGroup := by
  intro hsolv
  have hle : (⊤ : Subgroup (Equiv.Perm (Fin 5))) ≤
      rootMonodromyGroup.comap (Equiv.Perm.viaEmbeddingHom fin5ToRootFiber) := by
    rw [← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro ρ ⟨i, j, _, rfl⟩
    change Equiv.Perm.viaEmbeddingHom fin5ToRootFiber (Equiv.swap i j) ∈ rootMonodromyGroup
    rw [viaEmbeddingHom_swap]
    exact swap_mem_rootMonodromyGroup (fin5ToRootFiber i) (fin5ToRootFiber j)
  let φ : Equiv.Perm (Fin 5) →* rootMonodromyGroup :=
    (Equiv.Perm.viaEmbeddingHom fin5ToRootFiber).codRestrict rootMonodromyGroup
      (fun ρ => hle (Subgroup.mem_top ρ))
  have hφ_inj : Function.Injective φ := fun ρ₁ ρ₂ h =>
    Equiv.Perm.viaEmbeddingHom_injective fin5ToRootFiber (congrArg Subtype.val h)
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_isSolvable_injective hφ_inj)

/-! ### 4. Iterated Commutator Words and Non-Trivial Fiber Action at All Depths -/

/-- Evaluation of a formal word over `Fin N × Bool` as a concatenated loop at `a₀`. -/
noncomputable def evalLoopWord' {X : Type*} [TopologicalSpace X] {a₀ : X} {N : ℕ}
    (α : Fin N → Path a₀ a₀) : List (Fin N × Bool) → Path a₀ a₀
  | [] => Path.refl a₀
  | (i, true) :: w => (α i).trans (evalLoopWord' α w)
  | (i, false) :: w => (α i).symm.trans (evalLoopWord' α w)

/-- Formal inverse of a loop word. -/
def invLoopWord' {N : ℕ} (w : List (Fin N × Bool)) : List (Fin N × Bool) :=
  (w.map fun p => (p.1, !p.2)).reverse

/-- Formal commutator `u v u⁻¹ v⁻¹` of two loop words. -/
def commLoopWord' {N : ℕ} (u v : List (Fin N × Bool)) : List (Fin N × Bool) :=
  u ++ v ++ invLoopWord' u ++ invLoopWord' v

/-- Inclusion of `Fin (2 ^ d)` into the first half of `Fin (2 ^ (d + 1))`. -/
def leftShift' {d : ℕ} (i : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩

/-- Inclusion of `Fin (2 ^ d)` into the second half of `Fin (2 ^ (d + 1))`. -/
def rightShift' {d : ℕ} (i : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨i.1 + 2 ^ d, by have := i.2; rw [pow_succ]; omega⟩

/-- The `d`-th balanced iterated commutator word in `2 ^ d` independent generators. -/
def iterCommWord' : (d : ℕ) → List (Fin (2 ^ d) × Bool)
  | 0 => [(⟨0, by decide⟩, true)]
  | d + 1 =>
      commLoopWord'
        ((iterCommWord' d).map fun p => (leftShift' p.1, p.2))
        ((iterCommWord' d).map fun p => (rightShift' p.1, p.2))

/-- Reversed group evaluation matching path-concatenation order in `FundamentalGroup`. -/
def evalGroupWordRev' {G : Type*} [Group G] {N : ℕ} (g : Fin N → G) :
    List (Fin N × Bool) → G
  | [] => 1
  | (i, true) :: w => evalGroupWordRev' g w * g i
  | (i, false) :: w => evalGroupWordRev' g w * (g i)⁻¹

private theorem evalGroupWordRev'_append {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (u v : List (Fin N × Bool)) :
    evalGroupWordRev' g (u ++ v) = evalGroupWordRev' g v * evalGroupWordRev' g u := by
  induction u with
  | nil => simp [evalGroupWordRev']
  | cons p u ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev', ih, mul_assoc]

private theorem evalGroupWordRev'_invLoopWord' {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (w : List (Fin N × Bool)) :
    evalGroupWordRev' g (invLoopWord' w) = (evalGroupWordRev' g w)⁻¹ := by
  induction w with
  | nil => simp [invLoopWord', evalGroupWordRev']
  | cons p w ih =>
      have h1 : invLoopWord' (p :: w) = invLoopWord' w ++ [(p.1, !p.2)] := by
        simp [invLoopWord']
      rw [h1, evalGroupWordRev'_append, ih]
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev', mul_inv_rev]

private theorem evalGroupWordRev'_commLoopWord' {G : Type*} [Group G] {N : ℕ} (g : Fin N → G)
    (u v : List (Fin N × Bool)) :
    evalGroupWordRev' g (commLoopWord' u v) =
      (evalGroupWordRev' g v)⁻¹ * (evalGroupWordRev' g u)⁻¹ *
        evalGroupWordRev' g v * evalGroupWordRev' g u := by
  rw [commLoopWord', evalGroupWordRev'_append, evalGroupWordRev'_append, evalGroupWordRev'_append,
    evalGroupWordRev'_invLoopWord', evalGroupWordRev'_invLoopWord']
  group

private theorem evalGroupWordRev'_map {G : Type*} [Group G] {M N : ℕ}
    (g : Fin N → G) (f : Fin M → Fin N) (w : List (Fin M × Bool)) :
    evalGroupWordRev' g (w.map fun p => (f p.1, p.2)) = evalGroupWordRev' (g ∘ f) w := by
  induction w with
  | nil => simp [evalGroupWordRev']
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev', ih]

private theorem map_evalGroupWordRev' {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {N : ℕ} (g : Fin N → G) (w : List (Fin N × Bool)) :
    φ (evalGroupWordRev' g w) = evalGroupWordRev' (fun i => φ (g i)) w := by
  induction w with
  | nil => simp [evalGroupWordRev']
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩ <;> simp [evalGroupWordRev', ih]

private theorem threeCycle_apply_left {α : Type*} [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) a = b := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

private theorem threeCycle_apply_mid {α : Type*} [DecidableEq α]
    {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) b = c := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private theorem threeCycle_apply_right {α : Type*} [DecidableEq α] {a b c : α} :
    (Equiv.swap a b * Equiv.swap b c) c = a := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]

private theorem threeCycle_apply_of_ne {α : Type*} [DecidableEq α]
    {a b c x : α} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    (Equiv.swap a b * Equiv.swap b c) x = x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxb hxc,
    Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem threeCycle_inv {α : Type*} [DecidableEq α] (a b c : α) :
    (Equiv.swap a b * Equiv.swap b c)⁻¹ = Equiv.swap c b * Equiv.swap b a := by
  simp only [mul_inv_rev, Equiv.Perm.inv_def, Equiv.symm_swap]
  rw [Equiv.swap_comm a b, Equiv.swap_comm b c]

private theorem threeCycle_commutator {α : Type*} [DecidableEq α]
    {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (Equiv.swap a d * Equiv.swap d b)⁻¹ * (Equiv.swap a e * Equiv.swap e c)⁻¹ *
      (Equiv.swap a d * Equiv.swap d b) * (Equiv.swap a e * Equiv.swap e c) =
      Equiv.swap a b * Equiv.swap b c := by
  rw [threeCycle_inv a d b, threeCycle_inv a e c]
  ext x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycle_apply_left hae hac, threeCycle_apply_of_ne hae.symm hde.symm hbe.symm,
      threeCycle_apply_mid hac.symm hae.symm, threeCycle_apply_right,
      threeCycle_apply_left hab hac]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycle_apply_of_ne hab.symm hbe hbc, threeCycle_apply_right,
        threeCycle_apply_right, threeCycle_apply_of_ne hbc.symm hcd hac.symm,
        threeCycle_apply_mid hac hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycle_apply_right, threeCycle_apply_left had hab,
          threeCycle_apply_of_ne hcd.symm hde had.symm,
          threeCycle_apply_mid hab.symm had.symm, threeCycle_apply_right]
      · by_cases hxd : x = d
        · subst hxd
          rw [threeCycle_apply_of_ne had.symm hde hcd.symm, threeCycle_apply_mid hab hbd.symm,
            threeCycle_apply_of_ne hbc hbe hab.symm, threeCycle_apply_left hbd hab.symm,
            threeCycle_apply_of_ne had.symm hbd.symm hcd.symm]
        · by_cases hxe : x = e
          · subst hxe
            rw [threeCycle_apply_mid hac hce.symm,
              threeCycle_apply_of_ne hac.symm hcd hbc.symm,
              threeCycle_apply_left hce hac.symm, threeCycle_apply_of_ne hbe.symm hde.symm hae.symm,
              threeCycle_apply_of_ne hae.symm hbe.symm hce.symm]
          · rw [threeCycle_apply_of_ne hxa hxe hxc, threeCycle_apply_of_ne hxa hxd hxb,
              threeCycle_apply_of_ne hxc hxe hxa, threeCycle_apply_of_ne hxb hxd hxa,
              threeCycle_apply_of_ne hxa hxb hxc]

private theorem exists_rootFiber_not_mem (S : Finset RootFiber) :
    ∃ r : RootFiber, r ∉ S :=
  Infinite.exists_notMem_finset S

private theorem exists_perm_iterCommWord' :
    ∀ (d : ℕ) (a b c : RootFiber), a ≠ b → a ≠ c → b ≠ c →
      ∃ g : Fin (2 ^ d) → Equiv.Perm RootFiber,
        (∀ i, g i ∈ rootMonodromyGroup) ∧
        evalGroupWordRev' g (iterCommWord' d) = Equiv.swap a b * Equiv.swap b c := by
  intro d
  induction d with
  | zero =>
    intro a b c _ _ _
    refine ⟨fun _ => Equiv.swap a b * Equiv.swap b c, fun _ => ?_, ?_⟩
    · exact Subgroup.mul_mem _ (swap_mem_rootMonodromyGroup a b) (swap_mem_rootMonodromyGroup b c)
    · simp [iterCommWord', evalGroupWordRev']
  | succ d ih =>
    intro a b c hab hac hbc
    obtain ⟨d_pt, hd_mem⟩ := exists_rootFiber_not_mem ({a, b, c} : Finset RootFiber)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_mem
    rcases hd_mem with ⟨hda, hdb, hdc⟩
    obtain ⟨e_pt, he_mem⟩ := exists_rootFiber_not_mem ({a, b, c, d_pt} : Finset RootFiber)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_mem
    rcases he_mem with ⟨hea, heb, hec, hed⟩
    obtain ⟨g₁, hg₁_mem, hg₁_eq⟩ := ih a e_pt c (Ne.symm hea) hac hec
    obtain ⟨g₂, hg₂_mem, hg₂_eq⟩ := ih a d_pt b (Ne.symm hda) hab hdb
    let g : Fin (2 ^ (d + 1)) → Equiv.Perm RootFiber := fun i =>
      if h : i.1 < 2 ^ d then g₁ ⟨i.1, h⟩
      else g₂ ⟨i.1 - 2 ^ d, by
        have hi : i.1 < 2 ^ d * 2 := by simpa [pow_succ] using i.2
        omega⟩
    have hcomp₁ : g ∘ leftShift' = g₁ := by
      ext i x
      simp [g, leftShift']
    have hcomp₂ : g ∘ rightShift' = g₂ := by
      ext i x
      have hnot : ¬ (i.1 + 2 ^ d < 2 ^ d) := by omega
      simp [g, rightShift']
    refine ⟨g, fun i => ?_, ?_⟩
    · dsimp only [g]
      split_ifs
      · exact hg₁_mem _
      · exact hg₂_mem _
    · rw [iterCommWord', evalGroupWordRev'_commLoopWord', evalGroupWordRev'_map,
        evalGroupWordRev'_map, hcomp₁, hcomp₂, hg₁_eq, hg₂_eq]
      exact threeCycle_commutator hab hac (Ne.symm hda) (Ne.symm hea) hbc (Ne.symm hdb)
        (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) (Ne.symm hed)

private theorem fromPath_evalLoopWord' {X : Type*} [TopologicalSpace X] {x : X} {N : ℕ}
    (α : Fin N → Path x x) (w : List (Fin N × Bool)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWord' α w)) =
      evalGroupWordRev'
        (fun i => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) w := by
  induction w with
  | nil =>
    simp [evalLoopWord', evalGroupWordRev']
    rfl
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    cases b
    · simp only [evalLoopWord', evalGroupWordRev', Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      rw [← ih]
      ext
      simp [FundamentalGroup.mul_def, FundamentalGroup.inv_def]
    · simp only [evalLoopWord', evalGroupWordRev', Path.Homotopic.Quotient.mk_trans]
      rw [← ih]
      ext
      simp [FundamentalGroup.mul_def]

/-- For any formal word `w` whose reversed permutation evaluation moves the basepoint-transported
root of `z₀`, there exist loops `α : Fin N → Path x x` whose evaluated loop `evalLoopWord' α w`
acts non-trivially on `z₀` under covering monodromy. -/
theorem exists_evalLoopWord'_monodromy_ne {N : ℕ} (w : List (Fin N × Bool))
    (x : RegularDomain) (q : Path basePoint x) (z₀ : ↥(expAddMapCovering ⁻¹' {x}))
    (g : Fin N → Equiv.Perm RootFiber) (hg : ∀ i, g i ∈ rootMonodromyGroup)
    (hne : evalGroupWordRev' g w
      (rootFiberEquiv ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk q)).symm z₀)) ≠
      rootFiberEquiv ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
        (Path.Homotopic.Quotient.mk q)).symm z₀)) :
    ∃ α : Fin N → Path x x,
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWord' α w)) z₀ ≠ z₀ := by
  have hloop : ∀ i : Fin N, ∃ α₀ : Path basePoint basePoint,
      analyticMonodromyHom (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α₀)) = g i := by
    intro i
    rcases hg i with ⟨γ, hγ⟩
    refine ⟨Quotient.out γ.toPath, ?_⟩
    have hq : Path.Homotopic.Quotient.mk (Quotient.out γ.toPath) = γ.toPath := Quotient.out_eq _
    rw [hq]
    exact hγ
  choose α₀ hα₀ using hloop
  let α : Fin N → Path x x := fun i => (q.symm.trans (α₀ i)).trans q
  refine ⟨α, ?_⟩
  let eQ := TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
    (Path.Homotopic.Quotient.mk q)
  let ψ : Equiv.Perm RootFiber ≃* Equiv.Perm (expAddMapCovering ⁻¹' {x}) :=
    Equiv.permCongrHom (rootFiberEquiv.symm.trans eQ)
  have hperm_i : ∀ i : Fin N,
      isCoveringMap_expAddMapCovering.monodromyPerm x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) = ψ (g i) := by
    intro i
    have hconj : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α₀ i)) =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) := by
      ext
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
      dsimp only [α]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      set q' := Path.Homotopic.Quotient.mk q
      set a' := Path.Homotopic.Quotient.mk (α₀ i)
      rw [Path.Homotopic.Quotient.trans_assoc (q'.symm.trans a') q' q'.symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
        ← Path.Homotopic.Quotient.trans_assoc q' q'.symm a',
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    have hbase := isCoveringMap_expAddMapCovering.monodromyPerm_fundamentalGroupMulEquivOfPath_symm
      q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i)))
    rw [← hconj] at hbase
    have hgi : isCoveringMap_expAddMapCovering.monodromyPerm basePoint
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α₀ i))) =
        rootFiberEquiv.symm.permCongr (g i) := by
      rw [← hα₀ i, analyticMonodromyHom_apply]
      ext y
      simp [Equiv.permCongr_apply]
    rw [hgi] at hbase
    have h1 : isCoveringMap_expAddMapCovering.monodromyPerm x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))) =
        eQ.permCongr (eQ.symm.permCongr
          (isCoveringMap_expAddMapCovering.monodromyPerm x
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α i))))) := by
      ext y; simp
    rw [h1, ← hbase, permCongr_trans_apply]
    rfl
  have hmon_w :
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWord' α w)) z₀ =
      ψ (evalGroupWordRev' g w) z₀ := by
    change isCoveringMap_expAddMapCovering.monodromyPerm x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWord' α w))) z₀ =
      ψ (evalGroupWordRev' g w) z₀
    rw [fromPath_evalLoopWord', map_evalGroupWordRev', ← MulEquiv.coe_toMonoidHom ψ,
      map_evalGroupWordRev']
    simp only [MulEquiv.coe_toMonoidHom, hperm_i]
  rw [hmon_w]
  intro heq
  have hψ_apply : ψ (evalGroupWordRev' g w) z₀ =
      eQ (rootFiberEquiv.symm (evalGroupWordRev' g w (rootFiberEquiv (eQ.symm z₀)))) := rfl
  rw [hψ_apply] at heq
  have hz₀ : z₀ = eQ (rootFiberEquiv.symm (rootFiberEquiv (eQ.symm z₀))) := by
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  exact hne (rootFiberEquiv.symm.injective (eQ.injective (heq.trans hz₀)))

/-- **Iterated Commutator Non-Triviality (`solvability.tex:124`)**:
For every depth `d : ℕ`, every basepoint `x : RegularDomain`, and every fiber point
`z₀ : expAddMapCovering ⁻¹' {x}`, there exist `2 ^ d` loops at `x` whose `d`-th iterated
commutator word `iterCommWord' d` moves `z₀` under covering monodromy. -/
theorem exists_iterCommWord_monodromy_ne (d : ℕ) (x : RegularDomain)
    (z₀ : ↥(expAddMapCovering ⁻¹' {x})) :
    ∃ α : Fin (2 ^ d) → Path x x,
      isCoveringMap_expAddMapCovering.monodromy
        (Path.Homotopic.Quotient.mk (evalLoopWord' α (iterCommWord' d))) z₀ ≠ z₀ := by
  let q : Path basePoint x := PathConnectedSpace.somePath basePoint x
  let r₀ : RootFiber := rootFiberEquiv
    ((TauCeti.coveringFiberEquiv isCoveringMap_expAddMapCovering
      (Path.Homotopic.Quotient.mk q)).symm z₀)
  obtain ⟨b, hb⟩ := exists_rootFiber_not_mem ({r₀} : Finset RootFiber)
  simp only [Finset.mem_singleton] at hb
  obtain ⟨c, hc⟩ := exists_rootFiber_not_mem ({r₀, b} : Finset RootFiber)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨g, hg, hperm⟩ := exists_perm_iterCommWord' d r₀ b c (Ne.symm hb) (Ne.symm hc.1)
    (Ne.symm hc.2)
  refine exists_evalLoopWord'_monodromy_ne (iterCommWord' d) x q z₀ g hg ?_
  change evalGroupWordRev' g (iterCommWord' d) r₀ ≠ r₀
  rw [hperm, threeCycle_apply_left (Ne.symm hb) (Ne.symm hc.1)]
  exact hb

end Papers.arxiv_2312_02174

end
