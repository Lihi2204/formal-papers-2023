module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04438.AffineNielsen

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Homotopy.Contractible

/-!
# Section 6.3: Examples of Affine $n$-Valued Maps on Nilmanifolds

Formalizes Section 6.3 (`main.tex`, lines 1675–1835) of Charlotte
Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`), together with a non-abelian Heisenberg nilmanifold witness:

1. **Example 1** (`example1Map`, `thm_example1_torus`, `main.tex` lines 1676–1761): the $3$-valued
   affine map $f : T^2 \to D_3(T^2)$ on $T^2 = \mathbb{Z}^2 \backslash \mathbb{R}^2$ with basic
   lifting $\bar{f}^*_1(t, s) = (t/2, -s)$, $\bar{f}^*_2(t, s) = ((t + 1)/2, -s)$,
   $\bar{f}^*_3(t, s) = (-t, -s + 1/2)$, verifying its exact $6$ fixed points, $R(f) = 6$, and
   $N(f) = 6$.
2. **Example 2** (`example2Map`, `thm_example2_torus`, `main.tex` lines 1762–1835): the modified
   $3$-valued affine map $g : T^2 \to D_3(T^2)$ with $\bar{g}^*_1 = \bar{f}^*_1$,
   $\bar{g}^*_2 = \bar{f}^*_2$, $\bar{g}^*_3(t, s) = (t, -s + 1/2)$, verifying its infinite
   fixed-point set, $R(g) = \infty$, $N(g) = 2$, and exact essential fixed-point classes
   $\{p(0, 0)\}$ and $\{p(0, 1/2)\}$.
3. **Non-abelian Heisenberg Nilmanifold Witness** (`heisenbergAffineMap`,
   `thm_heisenberg_nonabelian_witness`): a $2$-valued affine map on the non-abelian $3$-dimensional
   Heisenberg nilmanifold $\mathrm{Heis}_3(\mathbb{Z}) \backslash \mathrm{Heis}_3(\mathbb{R})$
   ($\neg \mathrm{IsMulCommutative}(\mathrm{Heis}_3(\mathbb{R}))$) with $R(h) = 12$ and $N(h) = 12$.
-/

public section

open ContinuousMap ENNReal Filter Function Manifold Set TopologicalSpace Topology PaperLib.Topology
open CoveringOrbitConfigurationSpace
open scoped ContDiff Manifold Matrix Pointwise commutatorElement

namespace Papers.arxiv_2304_04438

/-! ### 1. Two-Dimensional Torus $T^2 = \mathbb{Z}^2 \backslash \mathbb{R}^2$ Infrastructure -/

section TorusSetup

/-- Universal covering Lie group $\mathbb{R}^2$ of the $2$-torus $T^2$. -/
abbrev TorusCover : Type := Multiplicative (EuclideanSpace ℝ (Fin 2))

instance instSimplyConnectedTorusCover : SimplyConnectedSpace TorusCover := by
  have : ContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨0, ⟨{
      toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2, continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩⟩
  let e : TorusCover ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Multiplicative.toAdd
      continuous_toFun := continuous_toAdd
      continuous_invFun := continuous_ofAdd }
  exact e.toHomotopyEquiv.simplyConnectedSpace

instance instIsNilpotentTorusCover : Group.IsNilpotent TorusCover :=
  ⟨1, eq_top_iff.mpr fun u _ ↦ Subgroup.mem_upperCentralSeries_succ_iff.mpr fun y ↦ by
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
      commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm u y⟩

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma exists_fin_three {P : Fin 3 → Prop} : (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by rcases fin_three_cases i with rfl | rfl | rfl <;> tauto,
    by rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩

/-- Integer lattice $\mathbb{Z}^2 \le \mathbb{R}^2$. -/
noncomputable abbrev TorusLattice : Subgroup TorusCover := QuotientGroup.euclideanIntLattice 2

/-- Two-dimensional torus $T^2 = \mathbb{Z}^2 \backslash \mathbb{R}^2$. -/
abbrev Torus2 : Type := NilmanifoldSpace TorusLattice

/-- Universal covering projection $p : \mathbb{R}^2 \to T^2$. -/
noncomputable abbrev torusProj : TorusCover → Torus2 := nilmanifoldProj TorusLattice

/-- Point $(t, s) \in \mathbb{R}^2$ in `TorusCover`. -/
@[expose] noncomputable def mkVec2 (t s : ℝ) : TorusCover :=
  Multiplicative.ofAdd (WithLp.toLp 2 ![t, s])

/-- Projected point $p(t, s) \in T^2$. -/
noncomputable def mkTorusPt (t s : ℝ) : Torus2 :=
  torusProj (mkVec2 t s)

@[simp] theorem mkVec2_coord0 (t s : ℝ) : (Multiplicative.toAdd (mkVec2 t s)).ofLp 0 = t := rfl
@[simp] theorem mkVec2_coord1 (t s : ℝ) : (Multiplicative.toAdd (mkVec2 t s)).ofLp 1 = s := rfl

theorem mkVec2_mul (t₁ s₁ t₂ s₂ : ℝ) :
    mkVec2 t₁ s₁ * mkVec2 t₂ s₂ = mkVec2 (t₁ + t₂) (s₁ + s₂) := by
  apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp

theorem mkVec2_eta (x : TorusCover) :
    mkVec2 ((Multiplicative.toAdd x).ofLp 0) ((Multiplicative.toAdd x).ofLp 1) = x := by
  apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl

theorem mkTorusPt_eq_iff (t₁ s₁ t₂ s₂ : ℝ) :
    mkTorusPt t₁ s₁ = mkTorusPt t₂ s₂ ↔
      (∃ a : ℤ, t₁ - t₂ = (a : ℝ)) ∧ (∃ b : ℤ, s₁ - s₂ = (b : ℝ)) := by
  rw [mkTorusPt, mkTorusPt, torusProj, nilmanifoldProj_def, LieGroup.Nilmanifold.mk_eq_mk_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hEq⟩
    rw [QuotientGroup.mem_euclideanIntLattice_iff] at hγ
    obtain ⟨a, ha⟩ := hγ 0
    obtain ⟨b, hb⟩ := hγ 1
    have h0 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 0) hEq
    have h1 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 1) hEq
    simp only [toAdd_mul, WithLp.ofLp_add, Pi.add_apply, mkVec2_coord0, mkVec2_coord1,
      ha, hb] at h0 h1
    exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨mkVec2 a b, ?_, ?_⟩
    · rw [QuotientGroup.mem_euclideanIntLattice_iff]
      intro i; fin_cases i
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
    · rw [mkVec2_mul]; congr 1 <;> linarith

private lemma half_not_int : ¬ ∃ a : ℤ, (-1 / 2 : ℝ) = (a : ℝ) := by
  rintro ⟨a, ha⟩
  have h2 : (-1 : ℝ) = ((2 * a : ℤ) : ℝ) := by push_cast; linarith
  have hZ : (-1 : ℤ) = 2 * a := by exact_mod_cast h2
  omega

/-- Diagonal Lie-group endomorphism $(t, s) \mapsto (a t, b s)$ on `TorusCover`. -/
@[expose] noncomputable def diagEnd2 (a b : ℝ) : TorusCover →* TorusCover where
  toFun x := mkVec2 (a * (Multiplicative.toAdd x).ofLp 0) (b * (Multiplicative.toAdd x).ofLp 1)
  map_one' := by
    change mkVec2 (a * 0) (b * 0) = 1
    simp only [mul_zero]
    apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> rfl
  map_mul' x y := by
    simp only [toAdd_mul, WithLp.ofLp_add, Pi.add_apply, mul_add, ← mkVec2_mul]

theorem continuous_diagEnd2 (a b : ℝ) : Continuous (diagEnd2 a b) := by
  let cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  have hc0 : Continuous (fun x : TorusCover ↦ (Multiplicative.toAdd x).ofLp 0) :=
    (continuous_apply 0).comp (cle.continuous.comp continuous_toAdd)
  have hc1 : Continuous (fun x : TorusCover ↦ (Multiplicative.toAdd x).ofLp 1) :=
    (continuous_apply 1).comp (cle.continuous.comp continuous_toAdd)
  change Continuous (fun x : TorusCover ↦
    Multiplicative.ofAdd (cle.symm ![a * (Multiplicative.toAdd x).ofLp 0,
      b * (Multiplicative.toAdd x).ofLp 1]))
  refine continuous_ofAdd.comp (cle.symm.continuous.comp (continuous_pi fun i ↦ ?_))
  fin_cases i
  · exact continuous_const.mul hc0
  · exact continuous_const.mul hc1

/-- Determinant of $I - (\mathrm{diag}(a, b))_*$ on $\mathfrak{g}(\mathbb{R}^2)$ equals
$(1 - a)(1 - b)$. -/
theorem det_one_sub_differentialEnd_diagEnd2 (a b : ℝ) :
    LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (diagEnd2 a b)
        (continuous_diagEnd2 a b)).toLinearMap) = (1 - a) * (1 - b) := by
  let hcont := continuous_diagEnd2 a b
  let e1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓡 2) (G := TorusCover)
  let cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let eLin : LeftInvariantDerivation (𝓡 2) TorusCover ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    e1.toLinearEquiv.trans cle.toLinearEquiv
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, 0; 0, 1 - b]
  have hconj : LinearMap.id - (LieGroup.differentialEnd (d := 2) (diagEnd2 a b) hcont).toLinearMap =
      eLin.symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ eLin.symm.symm.toLinearMap := by
    refine LinearMap.ext fun v ↦ eLin.injective ?_
    have hR_app : eLin ((eLin.symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ
        eLin.symm.symm.toLinearMap) v) = Matrix.toLin' M (eLin v) := by
      simp
    rw [hR_app]
    have hexp := LieGroup.lieExp_differentialEnd (d := 2) (diagEnd2 a b) hcont v
    have hexp_eq (u : LeftInvariantDerivation (𝓡 2) TorusCover) :
        Multiplicative.toAdd (lieExp (I := 𝓡 2) u) = e1 u := by
      conv_lhs => rw [← e1.symm_apply_apply u, QuotientGroup.lieExp_euclidean_eq]
      rfl
    have hL := hexp_eq (LieGroup.differentialEnd (d := 2) (diagEnd2 a b) hcont v)
    have hR : Multiplicative.toAdd (diagEnd2 a b (lieExp (I := 𝓡 2) v)) =
        WithLp.toLp 2 ![a * (e1 v).ofLp 0, b * (e1 v).ofLp 1] := by
      change Multiplicative.toAdd (mkVec2 _ _) = _
      rw [hexp_eq v]; rfl
    have he1 : (e1 (LieGroup.differentialEnd (d := 2) (diagEnd2 a b) hcont v)).ofLp =
        ![a * (e1 v).ofLp 0, b * (e1 v).ofLp 1] :=
      congrArg WithLp.ofLp (hL.symm.trans ((congrArg Multiplicative.toAdd hexp).trans hR))
    ext i
    simp only [eLin, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.coe_toLinearEquiv, cle, PiLp.continuousLinearEquiv_apply,
      map_sub, LinearMap.sub_apply, LinearMap.id_apply, LieHom.coe_toLinearMap, Pi.sub_apply, he1]
    fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] <;> ring
  rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two_of]
  ring

end TorusSetup

/-! ### 2. Example 1 (`main.tex`, lines 1676–1761): $R(f) = 6$ and $N(f) = 6$ on $T^2$ -/

section Example1

/-- Translation vectors $g_1 = (0, 0)$, $g_2 = (1/2, 0)$, $g_3 = (0, 1/2)$ of Example 1. -/
@[expose] noncomputable def example1Trans : Fin 3 → TorusCover
  | ⟨0, _⟩ => mkVec2 0 0
  | ⟨1, _⟩ => mkVec2 (1 / 2) 0
  | ⟨2, _⟩ => mkVec2 0 (1 / 2)

/-- Linear parts $\varphi_1 = \varphi_2 = \mathrm{diag}(1/2, -1)$, $\varphi_3 = \mathrm{diag}(-1,
-1)$ of Example 1 (`main.tex`, lines 1702–1732). -/
@[expose] noncomputable def example1End : Fin 3 → (TorusCover →* TorusCover)
  | ⟨0, _⟩ => diagEnd2 (1 / 2) (-1)
  | ⟨1, _⟩ => diagEnd2 (1 / 2) (-1)
  | ⟨2, _⟩ => diagEnd2 (-1) (-1)

theorem continuous_example1End (i : Fin 3) : Continuous (example1End i) := by
  fin_cases i <;> exact continuous_diagEnd2 _ _

/-- Basic lifting $\bar{f}^* : \mathbb{R}^2 \to F_3(\mathbb{R}^2, \mathbb{Z}^2)$ of Example 1. -/
@[expose] noncomputable def example1Lift : C(TorusCover, orbitConfigSpace torusProj 3) :=
  ⟨fun x ↦ ⟨fun i ↦ example1Trans i * example1End i x, fun i j hEq ↦ by
      by_contra hne
      let t := (Multiplicative.toAdd x).ofLp 0
      let s := (Multiplicative.toAdd x).ofLp 1
      have h0 : example1Trans 0 * example1End 0 x = mkVec2 (t / 2) (-s) := by
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      have h1 : example1Trans 1 * example1End 1 x = mkVec2 ((t + 1) / 2) (-s) := by
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      have h2 : example1Trans 2 * example1End 2 x = mkVec2 (-t) (-s + 1 / 2) := by
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      change torusProj (example1Trans i * example1End i x) =
        torusProj (example1Trans j * example1End j x) at hEq
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl
      · exact hne rfl
      · rw [h0, h1] at hEq
        obtain ⟨⟨a, ha⟩, -⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨a, by linarith⟩
      · rw [h0, h2] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨b, by linarith⟩
      · rw [h1, h0] at hEq
        obtain ⟨⟨a, ha⟩, -⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨a, by linarith⟩
      · exact hne rfl
      · rw [h1, h2] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨b, by linarith⟩
      · rw [h2, h0] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨b, by linarith⟩
      · rw [h2, h1] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨b, by linarith⟩
      · exact hne rfl⟩,
    CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
      continuous_const.mul (continuous_example1End i)⟩

theorem example1Lift_equivariant (γ : TorusLattice) (x : TorusCover) :
    (example1Lift (γ.1 * x)).proj = (example1Lift x).proj := by
  apply UnorderedConfigurationSpace.support_ext
  rw [support_proj, support_proj]
  have hγ := γ.2
  rw [QuotientGroup.mem_euclideanIntLattice_iff] at hγ
  obtain ⟨m, hm⟩ := hγ 0
  obtain ⟨k, hk⟩ := hγ 1
  let t := (Multiplicative.toAdd x).ofLp 0
  let s := (Multiplicative.toAdd x).ofLp 1
  have hgx0 : (Multiplicative.toAdd (γ.1 * x)).ofLp 0 = (m : ℝ) + t := by
    simp [hm, t]
  have hgx1 : (Multiplicative.toAdd (γ.1 * x)).ofLp 1 = (k : ℝ) + s := by
    simp [hk, s]
  have hbr0 (u : TorusCover) : torusProj (example1Lift u 0) =
      mkTorusPt ((Multiplicative.toAdd u).ofLp 0 / 2) (-(Multiplicative.toAdd u).ofLp 1) := by
    change torusProj (example1Trans 0 * example1End 0 u) = _
    dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have hbr1 (u : TorusCover) : torusProj (example1Lift u 1) =
      mkTorusPt (((Multiplicative.toAdd u).ofLp 0 + 1) / 2) (-(Multiplicative.toAdd u).ofLp 1) := by
    change torusProj (example1Trans 1 * example1End 1 u) = _
    dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have hbr2 (u : TorusCover) : torusProj (example1Lift u 2) =
      mkTorusPt (-(Multiplicative.toAdd u).ofLp 0) (-(Multiplicative.toAdd u).ofLp 1 + 1 / 2) := by
    change torusProj (example1Trans 2 * example1End 2 u) = _
    dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have h2_eq : torusProj (example1Lift (γ.1 * x) 2) = torusProj (example1Lift x 2) := by
    rw [hbr2, hbr2, hgx0, hgx1, mkTorusPt_eq_iff]
    exact ⟨⟨-m, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
  rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h0_eq : torusProj (example1Lift (γ.1 * x) 0) = torusProj (example1Lift x 0) := by
      rw [hbr0, hbr0, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    have h1_eq : torusProj (example1Lift (γ.1 * x) 1) = torusProj (example1Lift x 1) := by
      rw [hbr1, hbr1, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    ext y; simp only [Set.mem_range, Function.comp_apply, exists_fin_three, h0_eq, h1_eq, h2_eq]
  · have h0_eq : torusProj (example1Lift (γ.1 * x) 0) = torusProj (example1Lift x 1) := by
      rw [hbr0, hbr1, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    have h1_eq : torusProj (example1Lift (γ.1 * x) 1) = torusProj (example1Lift x 0) := by
      rw [hbr1, hbr0, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q + 1, by push_cast; dsimp only [t]; ring⟩,
        ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    ext y; simp only [Set.mem_range, Function.comp_apply, exists_fin_three, h0_eq, h1_eq, h2_eq]
    tauto

/-- **Example 1** (`main.tex`, lines 1678–1680): the $3$-valued affine map $f : T^2 \to D_3(T^2)$
sending $p(t, s)$ to $\{p(t/2, -s), p((t+1)/2, -s), p(-t, -s + 1/2)\}$. -/
@[expose] noncomputable def example1Map : nValuedMap Torus2 3 :=
  descendOrbitLift TorusLattice example1Lift example1Lift_equivariant

/-- **Complete Verification of Example 1** (`main.tex`, lines 1676–1761):
1. `example1Map` is an affine $3$-valued map on $T^2 = \mathbb{Z}^2 \backslash \mathbb{R}^2$.
2. Its fixed-point set consists of the $6$ pairwise distinct points $p(0, 0)$, $p(0, 1/2)$,
   $p(0, 1/4)$, $p(0, 3/4)$, $p(1/2, 1/4)$, $p(1/2, 3/4)$, so $|\mathrm{Fix}(f)| = 6$.
3. $R(f) = 6$ and $N(f) = 6$. -/
theorem thm_example1_torus :
    let _ : MetricSpace Torus2 := metrizableSpaceMetric Torus2
    let hp := nilmanifoldCovering TorusLattice
    IsAffineNValuedMap 2 TorusLattice example1Map ∧
      fixSet example1Map =
        {mkTorusPt 0 0, mkTorusPt 0 (1 / 2), mkTorusPt 0 (1 / 4),
         mkTorusPt 0 (3 / 4), mkTorusPt (1 / 2) (1 / 4), mkTorusPt (1 / 2) (3 / 4)} ∧
      Set.ncard (fixSet example1Map) = 6 ∧
      reidemeisterNumber hp example1Map = 6 ∧
      nielsenNumber hp example1Map = 6 := by
  dsimp only
  let _ : MetricSpace Torus2 := metrizableSpaceMetric Torus2
  let hp := nilmanifoldCovering TorusLattice
  have hproj : proj ∘ example1Lift = example1Map ∘ torusProj := rfl
  have haff : IsAffineNValuedMap 2 TorusLattice example1Map :=
    ⟨example1Lift, hproj, fun i ↦ (isLieGroupAffineMap_iff_continuous 2 _).mpr
      ⟨example1Trans i, example1End i, continuous_example1End i, fun _ ↦ rfl⟩⟩
  -- Compute `R(f) = 6` and `N(f) = 6` from Theorem 6.13
  obtain ⟨hR, hN, hRN⟩ := thm_main_affine_reidemeister_and_nielsen (d := 2) TorusLattice
    example1Map example1Lift hproj example1Trans example1End continuous_example1End (fun _ _ ↦ rfl)
  have hdet0 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example1End 0)
        (continuous_example1End 0)).toLinearMap) = 1 := by
    change LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (diagEnd2 (1 / 2) (-1)) _).toLinearMap) = 1
    rw [det_one_sub_differentialEnd_diagEnd2]; norm_num
  have hdet1 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example1End 1)
        (continuous_example1End 1)).toLinearMap) = 1 := hdet0
  have hdet2 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example1End 2)
        (continuous_example1End 2)).toLinearMap) = 4 := by
    change LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (diagEnd2 (-1) (-1)) _).toLinearMap) = 4
    rw [det_one_sub_differentialEnd_diagEnd2]; norm_num
  have hN_eq : nielsenNumber hp example1Map = 6 := by
    rw [Fin.sum_univ_three, hdet0, hdet1, hdet2] at hN
    norm_num at hN
    exact_mod_cast hN
  have hR_eq : reidemeisterNumber hp example1Map = 6 := by
    rw [Fin.sum_univ_three, hdet0, hdet1, hdet2,
      Group.ennrealAbsInf_of_ne_zero one_ne_zero,
      Group.ennrealAbsInf_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0),
      abs_of_pos zero_lt_one, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      show (1 : ℝ≥0∞) + 1 + 4 = ((6 : ℕ∞)).toENNReal by
        rw [ENat.toENNReal_ofNat]; norm_cast] at hR
    exact ENat.toENNReal_inj.mp hR
  -- Exact fixed-point set of `example1Map`
  have hfix_set : fixSet example1Map =
      {mkTorusPt 0 0, mkTorusPt 0 (1 / 2), mkTorusPt 0 (1 / 4),
       mkTorusPt 0 (3 / 4), mkTorusPt (1 / 2) (1 / 4), mkTorusPt (1 / 2) (3 / 4)} := by
    ext y
    obtain ⟨x, rfl⟩ := LieGroup.Nilmanifold.mk_surjective TorusLattice y
    let t := (Multiplicative.toAdd x).ofLp 0
    let s := (Multiplicative.toAdd x).ofLp 1
    have hx_eq : LieGroup.Nilmanifold.mk TorusLattice x = mkTorusPt t s :=
      congrArg torusProj (mkVec2_eta x).symm
    rw [hx_eq, mem_fixSet_iff]
    have hsupp : (example1Map (mkTorusPt t s)).support =
        {mkTorusPt (t / 2) (-s), mkTorusPt ((t + 1) / 2) (-s), mkTorusPt (-t) (-s + 1 / 2)} := by
      have hs1 : (example1Map (torusProj (mkVec2 t s))).support =
          Set.range (torusProj ∘ example1Lift (mkVec2 t s)) :=
        (congrArg UnorderedConfigurationSpace.support (congrFun hproj (mkVec2 t s)).symm).trans
          (support_proj _)
      rw [mkTorusPt, hs1]
      ext z; simp only [Set.mem_range, Function.comp_apply, exists_fin_three,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      have hb0 : torusProj (example1Lift (mkVec2 t s) 0) = mkTorusPt (t / 2) (-s) := by
        change torusProj (example1Trans 0 * example1End 0 (mkVec2 t s)) = _
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      have hb1 : torusProj (example1Lift (mkVec2 t s) 1) = mkTorusPt ((t + 1) / 2) (-s) := by
        change torusProj (example1Trans 1 * example1End 1 (mkVec2 t s)) = _
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      have hb2 : torusProj (example1Lift (mkVec2 t s) 2) = mkTorusPt (-t) (-s + 1 / 2) := by
        change torusProj (example1Trans 2 * example1End 2 (mkVec2 t s)) = _
        dsimp only [example1Trans, example1End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      rw [hb0, hb1, hb2]
      simp only [eq_comm]
    rw [hsupp]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mkTorusPt_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
      · rcases Int.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨2 * a, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨2 * a, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
      · rcases Int.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
      · rcases Int.even_or_odd a with ⟨qa, hqa⟩ | ⟨qa, hqa⟩ <;>
          rcases Int.even_or_odd b with ⟨qb, hqb⟩ | ⟨qb, hqb⟩
        · right; right; left
          exact ⟨⟨qa, by subst hqa; push_cast at *; linarith⟩,
            ⟨qb, by subst hqb; push_cast at *; linarith⟩⟩
        · right; right; right; left
          exact ⟨⟨qa, by subst hqa; push_cast at *; linarith⟩,
            ⟨qb, by subst hqb; push_cast at *; linarith⟩⟩
        · right; right; right; right; left
          exact ⟨⟨qa, by subst hqa; push_cast at *; linarith⟩,
            ⟨qb, by subst hqb; push_cast at *; linarith⟩⟩
        · right; right; right; right; right
          exact ⟨⟨qa, by subst hqa; push_cast at *; linarith⟩,
            ⟨qb, by subst hqb; push_cast at *; linarith⟩⟩
    · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ |
        ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
      · rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b, by push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b, by push_cast at *; linarith⟩⟩
      · rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
      · right; right
        exact ⟨⟨2 * a, by push_cast at *; linarith⟩, ⟨2 * b, by push_cast at *; linarith⟩⟩
      · right; right
        exact ⟨⟨2 * a, by push_cast at *; linarith⟩, ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
      · right; right
        exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩, ⟨2 * b, by push_cast at *; linarith⟩⟩
      · right; right
        exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩, ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
  -- Since `N(f) ≤ |Fix(f)|` and `Fix(f)` is a 6-element union, `ncard (Fix(f)) = 6`
  have hle6 : (fixSet example1Map).ncard ≤ 6 := by
    rw [hfix_set]
    refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
              (by simp) 1)) 1)) 1)) 1)) 1)
  have hfin_fix : (fixSet example1Map).Finite := by
    rw [hfix_set]; simp
  have hge6 : 6 ≤ (fixSet example1Map).ncard := by
    have _ : Finite (fixSet example1Map) := hfin_fix
    have hcard_eq : Nat.card (fixSet example1Map) = (fixSet example1Map).ncard := by
      rw [← Set.ncard_univ, ← Set.ncard_image_of_injective _ Subtype.val_injective,
        Subtype.coe_image_univ]
    have hlow := nielsenNumber_le_card_fixSet hp example1Map
    rw [hN_eq, ENat.card_eq_coe_natCard, hcard_eq] at hlow
    exact WithTop.coe_le_coe.mp hlow
  exact ⟨haff, hfix_set, le_antisymm hle6 hge6, hR_eq, hN_eq⟩

end Example1

/-! ### 3. Example 2 (`main.tex`, lines 1762–1835): $R(g) = \infty$ and $N(g) = 2$ on $T^2$ -/

section Example2

/-- Linear parts $\varphi_1 = \varphi_2 = \mathrm{diag}(1/2, -1)$, $\varphi_3 = \mathrm{diag}(1,
-1)$ of Example 2 (`main.tex`, lines 1789–1806). -/
noncomputable def example2End : Fin 3 → (TorusCover →* TorusCover)
  | ⟨0, _⟩ => diagEnd2 (1 / 2) (-1)
  | ⟨1, _⟩ => diagEnd2 (1 / 2) (-1)
  | ⟨2, _⟩ => diagEnd2 1 (-1)

theorem continuous_example2End (i : Fin 3) : Continuous (example2End i) := by
  fin_cases i <;> exact continuous_diagEnd2 _ _

/-- Basic lifting $\bar{g}^* : \mathbb{R}^2 \to F_3(\mathbb{R}^2, \mathbb{Z}^2)$ of Example 2. -/
noncomputable def example2Lift : C(TorusCover, orbitConfigSpace torusProj 3) :=
  ⟨fun x ↦ ⟨fun i ↦ example1Trans i * example2End i x, fun i j hEq ↦ by
      by_contra hne
      let t := (Multiplicative.toAdd x).ofLp 0
      let s := (Multiplicative.toAdd x).ofLp 1
      have h0 : example1Trans 0 * example2End 0 x = mkVec2 (t / 2) (-s) := by
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      have h1 : example1Trans 1 * example2End 1 x = mkVec2 ((t + 1) / 2) (-s) := by
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      have h2 : example1Trans 2 * example2End 2 x = mkVec2 t (-s + 1 / 2) := by
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [mkVec2_mul]; congr 1 <;> ring
      change torusProj (example1Trans i * example2End i x) =
        torusProj (example1Trans j * example2End j x) at hEq
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl
      · exact hne rfl
      · rw [h0, h1] at hEq
        obtain ⟨⟨a, ha⟩, -⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨a, by linarith⟩
      · rw [h0, h2] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨b, by linarith⟩
      · rw [h1, h0] at hEq
        obtain ⟨⟨a, ha⟩, -⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨a, by linarith⟩
      · exact hne rfl
      · rw [h1, h2] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
        exact half_not_int ⟨b, by linarith⟩
      · rw [h2, h0] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨b, by linarith⟩
      · rw [h2, h1] at hEq
        obtain ⟨-, ⟨b, hb⟩⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq.symm
        exact half_not_int ⟨b, by linarith⟩
      · exact hne rfl⟩,
    CoveringOrbitConfigurationSpace.continuous_iff.mpr fun i ↦
      continuous_const.mul (continuous_example2End i)⟩

theorem example2Lift_equivariant (γ : TorusLattice) (x : TorusCover) :
    (example2Lift (γ.1 * x)).proj = (example2Lift x).proj := by
  apply UnorderedConfigurationSpace.support_ext
  rw [support_proj, support_proj]
  have hγ := γ.2
  rw [QuotientGroup.mem_euclideanIntLattice_iff] at hγ
  obtain ⟨m, hm⟩ := hγ 0
  obtain ⟨k, hk⟩ := hγ 1
  let t := (Multiplicative.toAdd x).ofLp 0
  let s := (Multiplicative.toAdd x).ofLp 1
  have hgx0 : (Multiplicative.toAdd (γ.1 * x)).ofLp 0 = (m : ℝ) + t := by simp [hm, t]
  have hgx1 : (Multiplicative.toAdd (γ.1 * x)).ofLp 1 = (k : ℝ) + s := by simp [hk, s]
  have hbr0 (u : TorusCover) : torusProj (example2Lift u 0) =
      mkTorusPt ((Multiplicative.toAdd u).ofLp 0 / 2) (-(Multiplicative.toAdd u).ofLp 1) := by
    change torusProj (example1Trans 0 * example2End 0 u) = _
    dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have hbr1 (u : TorusCover) : torusProj (example2Lift u 1) =
      mkTorusPt (((Multiplicative.toAdd u).ofLp 0 + 1) / 2) (-(Multiplicative.toAdd u).ofLp 1) := by
    change torusProj (example1Trans 1 * example2End 1 u) = _
    dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have hbr2 (u : TorusCover) : torusProj (example2Lift u 2) =
      mkTorusPt ((Multiplicative.toAdd u).ofLp 0) (-(Multiplicative.toAdd u).ofLp 1 + 1 / 2) := by
    change torusProj (example1Trans 2 * example2End 2 u) = _
    dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkTorusPt]
    rw [mkVec2_mul]; congr 2 <;> ring
  have h2_eq : torusProj (example2Lift (γ.1 * x) 2) = torusProj (example2Lift x 2) := by
    rw [hbr2, hbr2, hgx0, hgx1, mkTorusPt_eq_iff]
    exact ⟨⟨m, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
  rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · have h0_eq : torusProj (example2Lift (γ.1 * x) 0) = torusProj (example2Lift x 0) := by
      rw [hbr0, hbr0, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    have h1_eq : torusProj (example2Lift (γ.1 * x) 1) = torusProj (example2Lift x 1) := by
      rw [hbr1, hbr1, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    ext y; simp only [Set.mem_range, Function.comp_apply, exists_fin_three, h0_eq, h1_eq, h2_eq]
  · have h0_eq : torusProj (example2Lift (γ.1 * x) 0) = torusProj (example2Lift x 1) := by
      rw [hbr0, hbr1, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q, by push_cast; dsimp only [t]; ring⟩, ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    have h1_eq : torusProj (example2Lift (γ.1 * x) 1) = torusProj (example2Lift x 0) := by
      rw [hbr1, hbr0, hgx0, hgx1, hq, mkTorusPt_eq_iff]
      exact ⟨⟨q + 1, by push_cast; dsimp only [t]; ring⟩,
        ⟨-k, by push_cast; dsimp only [s]; ring⟩⟩
    ext y; simp only [Set.mem_range, Function.comp_apply, exists_fin_three, h0_eq, h1_eq, h2_eq]
    tauto

/-- **Example 2** (`main.tex`, lines 1765–1766): the modified $3$-valued affine map
$g : T^2 \to D_3(T^2)$ sending $p(t, s)$ to $\{p(t/2, -s), p((t+1)/2, -s), p(t, -s + 1/2)\}$. -/
@[expose] noncomputable def example2Map : nValuedMap Torus2 3 :=
  descendOrbitLift TorusLattice example2Lift example2Lift_equivariant

/-- **Complete Verification of Example 2** (`main.tex`, lines 1762–1835):
1. `example2Map` is an affine $3$-valued map on $T^2 = \mathbb{Z}^2 \backslash \mathbb{R}^2$.
2. Its fixed-point set equals $\{p(0, 0), p(0, 1/2)\} \cup \{p(t, 1/4) \mid t \in \mathbb{R}\} \cup
   \{p(t, 3/4) \mid t \in \mathbb{R}\}$ and is infinite.
3. $R(g) = \infty$ (`⊤`) and $N(g) = 2$.
4. The essential fixed-point classes of $g$ are precisely $\{p(0, 0)\}$ and $\{p(0, 1/2)\}$. -/
theorem thm_example2_torus :
    let _ : MetricSpace Torus2 := metrizableSpaceMetric Torus2
    let hp := nilmanifoldCovering TorusLattice
    let hproj : proj ∘ example2Lift = example2Map ∘ torusProj := rfl
    IsAffineNValuedMap 2 TorusLattice example2Map ∧
      fixSet example2Map =
        ({mkTorusPt 0 0, mkTorusPt 0 (1 / 2)} ∪
          {y : Torus2 | ∃ t : ℝ, y = mkTorusPt t (1 / 4) ∨ y = mkTorusPt t (3 / 4)}) ∧
      (fixSet example2Map).Infinite ∧
      reidemeisterNumber hp example2Map = ⊤ ∧
      nielsenNumber hp example2Map = 2 ∧
      {C : Set Torus2 | ∃ c : Quotient (liftFactorSetoid hp example2Map example2Lift hproj),
        C = fixedPointClass hp example2Map example2Lift hproj c ∧
        Dynamics.multivaluedFixedPointIndex example2Map C ≠ 0} =
        {{mkTorusPt 0 0}, {mkTorusPt 0 (1 / 2)}} := by
  dsimp only
  let _ : MetricSpace Torus2 := metrizableSpaceMetric Torus2
  let hp := nilmanifoldCovering TorusLattice
  have hproj : proj ∘ example2Lift = example2Map ∘ torusProj := rfl
  have haff : IsAffineNValuedMap 2 TorusLattice example2Map :=
    ⟨example2Lift, hproj, fun i ↦ (isLieGroupAffineMap_iff_continuous 2 _).mpr
      ⟨example1Trans i, example2End i, continuous_example2End i, fun _ ↦ rfl⟩⟩
  obtain ⟨hR, hN, -⟩ := thm_main_affine_reidemeister_and_nielsen (d := 2) TorusLattice example2Map
    example2Lift hproj example1Trans example2End continuous_example2End (fun _ _ ↦ rfl)
  have hdet0 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example2End 0)
        (continuous_example2End 0)).toLinearMap) = 1 := by
    change LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (diagEnd2 (1 / 2) (-1)) _).toLinearMap) = 1
    rw [det_one_sub_differentialEnd_diagEnd2]; norm_num
  have hdet1 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example2End 1)
        (continuous_example2End 1)).toLinearMap) = 1 := hdet0
  have hdet2 : LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (example2End 2)
        (continuous_example2End 2)).toLinearMap) = 0 := by
    change LinearMap.det (LinearMap.id -
      (LieGroup.differentialEnd (d := 2) (diagEnd2 1 (-1)) _).toLinearMap) = 0
    rw [det_one_sub_differentialEnd_diagEnd2]; norm_num
  have hR_eq : reidemeisterNumber hp example2Map = ⊤ := by
    rw [Fin.sum_univ_three, hdet0, hdet1, hdet2, Group.ennrealAbsInf_zero] at hR
    exact ENat.toENNReal_eq_top.mp (eq_top_iff.mpr (hR ▸ le_add_self))
  have hN_eq : nielsenNumber hp example2Map = 2 := by
    rw [Fin.sum_univ_three, hdet0, hdet1, hdet2] at hN
    norm_num at hN
    exact_mod_cast hN
  -- Exact fixed-point set of `example2Map`
  have hfix_set : fixSet example2Map =
      ({mkTorusPt 0 0, mkTorusPt 0 (1 / 2)} ∪
        {y : Torus2 | ∃ t : ℝ, y = mkTorusPt t (1 / 4) ∨ y = mkTorusPt t (3 / 4)}) := by
    ext y
    obtain ⟨x, rfl⟩ := LieGroup.Nilmanifold.mk_surjective TorusLattice y
    let t := (Multiplicative.toAdd x).ofLp 0
    let s := (Multiplicative.toAdd x).ofLp 1
    have hx_eq : LieGroup.Nilmanifold.mk TorusLattice x = mkTorusPt t s :=
      congrArg torusProj (mkVec2_eta x).symm
    rw [hx_eq, mem_fixSet_iff]
    have hsupp : (example2Map (mkTorusPt t s)).support =
        {mkTorusPt (t / 2) (-s), mkTorusPt ((t + 1) / 2) (-s), mkTorusPt t (-s + 1 / 2)} := by
      have hs1 : (example2Map (torusProj (mkVec2 t s))).support =
          Set.range (torusProj ∘ example2Lift (mkVec2 t s)) :=
        (congrArg UnorderedConfigurationSpace.support (congrFun hproj (mkVec2 t s)).symm).trans
          (support_proj _)
      rw [mkTorusPt, hs1]
      ext z; simp only [Set.mem_range, Function.comp_apply, exists_fin_three,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      have hb0 : torusProj (example2Lift (mkVec2 t s) 0) = mkTorusPt (t / 2) (-s) := by
        change torusProj (example1Trans 0 * example2End 0 (mkVec2 t s)) = _
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      have hb1 : torusProj (example2Lift (mkVec2 t s) 1) = mkTorusPt ((t + 1) / 2) (-s) := by
        change torusProj (example1Trans 1 * example2End 1 (mkVec2 t s)) = _
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      have hb2 : torusProj (example2Lift (mkVec2 t s) 2) = mkTorusPt t (-s + 1 / 2) := by
        change torusProj (example1Trans 2 * example2End 2 (mkVec2 t s)) = _
        dsimp only [example1Trans, example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk,
          mkTorusPt]; rw [mkVec2_mul]; congr 2 <;> simp; ring
      rw [hb0, hb1, hb2]
      simp only [eq_comm]
    rw [hsupp]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      mkTorusPt_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨_, ⟨b, hb⟩⟩)
      · left
        rcases Int.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨2 * a, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
        · right
          exact ⟨⟨2 * a, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
      · left
        rcases Int.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
        · right
          exact ⟨⟨2 * a + 1, by push_cast at *; linarith⟩,
            ⟨q, by subst hq; push_cast at *; linarith⟩⟩
      · right
        rcases Int.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨t, Or.inl ⟨⟨0, by simp⟩, ⟨q, by subst hq; push_cast at *; linarith⟩⟩⟩
        · exact ⟨t, Or.inr ⟨⟨0, by simp⟩, ⟨q, by subst hq; push_cast at *; linarith⟩⟩⟩
    · rintro ((⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩) |
        ⟨t', ⟨⟨_a, _ha⟩, ⟨b, hb⟩⟩ | ⟨⟨_a, _ha⟩, ⟨b, hb⟩⟩⟩)
      · rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b, by push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b, by push_cast at *; linarith⟩⟩
      · rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
        · right; left
          exact ⟨⟨q, by subst hq; push_cast at *; linarith⟩,
            ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
      · right; right; exact ⟨⟨0, by simp⟩, ⟨2 * b, by push_cast at *; linarith⟩⟩
      · right; right; exact ⟨⟨0, by simp⟩, ⟨2 * b + 1, by push_cast at *; linarith⟩⟩
  -- Infinite fixed-point set via `t ∈ [0, 1) ↦ p(t, 1/4)`
  have hfix_inf : (fixSet example2Map).Infinite := by
    let emb : Set.Ico (0 : ℝ) 1 → Torus2 := fun t ↦ mkTorusPt t.1 (1 / 4)
    have hemb_inj : Function.Injective emb := fun t₁ t₂ hEq ↦ by
      obtain ⟨⟨a, ha⟩, -⟩ := (mkTorusPt_eq_iff _ _ _ _).mp hEq
      have hlt1 : (-1 : ℝ) < (a : ℝ) := by linarith [t₁.2.1, t₂.2.2]
      have hlt2 : (a : ℝ) < 1 := by linarith [t₁.2.2, t₂.2.1]
      have ha0 : a = 0 := by
        have h1 : (-1 : ℤ) < a := Int.cast_lt.mp (by simpa using hlt1)
        have h2 : a < (1 : ℤ) := Int.cast_lt.mp (by simpa using hlt2)
        omega
      exact Subtype.ext (by subst ha0; simp at ha; linarith)
    have hIco_inf : Infinite (Set.Ico (0 : ℝ) 1) :=
      Set.infinite_coe_iff.mpr (Set.Ico_infinite zero_lt_one)
    refine ((Set.infinite_range_iff hemb_inj).mpr hIco_inf).mono ?_
    rintro y ⟨t, rfl⟩
    rw [hfix_set]
    exact Set.mem_union_right _ ⟨t.1, Or.inl rfl⟩
  -- Essential fixed-point classes are `{p(0, 0)}` and `{p(0, 1/2)}`
  have hess_eq : {C : Set Torus2 |
      ∃ c : Quotient (liftFactorSetoid hp example2Map example2Lift hproj),
        C = fixedPointClass hp example2Map example2Lift hproj c ∧
        Dynamics.multivaluedFixedPointIndex example2Map C ≠ 0} =
      {{mkTorusPt 0 0}, {mkTorusPt 0 (1 / 2)}} := by
    -- Any lift-factor `(γ, 0)` or `(γ, 1)` has singleton fixed-point class equal to `{p(0,0)}` or
    -- `{p(0, 1/2)}`
    have hcls01 : ∀ (γ : TorusLattice) (i : Fin 3), i ≠ 2 →
        fixedPointClass hp example2Map example2Lift hproj (Quotient.mk _ (γ, i)) =
          {mkTorusPt 0 0} ∨
        fixedPointClass hp example2Map example2Lift hproj (Quotient.mk _ (γ, i)) =
          {mkTorusPt 0 (1 / 2)} := by
      intro γ i hi2
      have hγ := γ.2
      rw [QuotientGroup.mem_euclideanIntLattice_iff] at hγ
      obtain ⟨m, hm⟩ := hγ 0
      obtain ⟨k, hk⟩ := hγ 1
      have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi2 ⊢
      rcases hi01 with rfl | rfl
      · have hset : {x : TorusCover | liftFactorMap example2Lift γ 0 x = x} =
            {mkVec2 (2 * m) (k / 2)} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, liftFactorMap_apply]
          change γ.1 * (example1Trans 0 * example2End 0 x) = x ↔ _
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h0 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 0) h
            have h1 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 1) h
            simp only [toAdd_mul, WithLp.ofLp_add, Pi.add_apply, hm, hk, example1Trans,
              example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkVec2_coord0,
              mkVec2_coord1] at h0 h1
            rw [← mkVec2_eta x]; congr 1 <;> linarith
          · subst h
            apply Multiplicative.toAdd.injective; ext j; fin_cases j <;>
              simp [hm, hk, example1Trans, example2End, diagEnd2] <;> ring
        rw [fixedPointClass_mk, hset, Set.image_singleton]
        change {mkTorusPt _ _} = _ ∨ {mkTorusPt _ _} = _
        rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; congr 1; rw [mkTorusPt_eq_iff]
          exact ⟨⟨2 * m, by push_cast; ring⟩, ⟨q, by subst hq; push_cast; ring⟩⟩
        · right; congr 1; rw [mkTorusPt_eq_iff]
          exact ⟨⟨2 * m, by push_cast; ring⟩, ⟨q, by subst hq; push_cast; ring⟩⟩
      · have hset : {x : TorusCover | liftFactorMap example2Lift γ 1 x = x} =
            {mkVec2 (2 * m + 1) (k / 2)} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, liftFactorMap_apply]
          change γ.1 * (example1Trans 1 * example2End 1 x) = x ↔ _
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have h0 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 0) h
            have h1 := congrArg (fun u : TorusCover ↦ (Multiplicative.toAdd u).ofLp 1) h
            simp only [toAdd_mul, WithLp.ofLp_add, Pi.add_apply, hm, hk, example1Trans,
              example2End, diagEnd2, MonoidHom.coe_mk, OneHom.coe_mk, mkVec2_coord0,
              mkVec2_coord1] at h0 h1
            rw [← mkVec2_eta x]; congr 1 <;> linarith
          · subst h
            apply Multiplicative.toAdd.injective; ext j; fin_cases j <;>
              simp [hm, hk, example1Trans, example2End, diagEnd2] <;> ring
        rw [fixedPointClass_mk, hset, Set.image_singleton]
        change {mkTorusPt _ _} = _ ∨ {mkTorusPt _ _} = _
        rcases Int.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; congr 1; rw [mkTorusPt_eq_iff]
          exact ⟨⟨2 * m + 1, by push_cast; ring⟩, ⟨q, by subst hq; push_cast; ring⟩⟩
        · right; congr 1; rw [mkTorusPt_eq_iff]
          exact ⟨⟨2 * m + 1, by push_cast; ring⟩, ⟨q, by subst hq; push_cast; ring⟩⟩
    -- Orbit `O₂ = ⟦2⟧` has `irreducibleSubmap` with `det = 0`, so every `(γ, 2)` has index `0`
    let O₂ := Quotient.mk (permOrbitSetoid hp example2Map example2Lift hproj) (2 : Fin 3)
    have hidx_2_zero : ∀ γ : TorusLattice,
        Dynamics.multivaluedFixedPointIndex example2Map
          (fixedPointClass hp example2Map example2Lift hproj (Quotient.mk _ (γ, 2))) = 0 := by
      intro γ
      let fO₂ := irreducibleSubmap hp example2Map example2Lift hproj O₂
      let FO₂ := affineIrreducibleLift TorusLattice example2Map example2Lift hproj O₂
      have hFO₂ := affineIrreducibleLift_proj TorusLattice example2Map example2Lift hproj O₂
      let eO₂ := (Finite.equivFin (Dynamics.orbitIndex hp example2Map example2Lift hproj O₂)).symm
      let gO₂ : Fin (orbitSize hp example2Map example2Lift hproj O₂) → TorusCover :=
        fun j ↦ example1Trans (eO₂ j).1
      have hFO₂_aff : ∀ j x, FO₂ x j = gO₂ j * example2End 2 x := fun j x ↦ by
        have horb : (permOrbitSetoid hp example2Map example2Lift hproj).r (eO₂ j).1 2 :=
          Quotient.exact (eO₂ j).2
        have hφj := affine_endomorphism_eq_of_permOrbit TorusLattice example2Map example2Lift
          hproj (fun _ ↦ rfl) (fun _ ↦ rfl) horb
        change example1Trans (eO₂ j).1 * example2End (eO₂ j).1 x = _
        rw [hφj]
      have : NeZero (orbitSize hp example2Map example2Lift hproj O₂) :=
        ⟨(pos_orbitSize hp example2Map example2Lift hproj O₂).ne'⟩
      have hzero_O₂ := (reidemeisterNumber_eq_top_and_index_zero_of_det_eq_zero (d := 2)
        TorusLattice fO₂ FO₂ hFO₂ gO₂ (example2End 2) (continuous_example2End 2) hFO₂_aff hdet2).2
      let j₂ : Fin (orbitSize hp example2Map example2Lift hproj O₂) := eO₂.symm ⟨2, rfl⟩
      have heO₂_j₂ : (eO₂ j₂).1 = 2 := congrArg Subtype.val (eO₂.apply_symm_apply ⟨2, rfl⟩)
      have hset_eq : fixedPointClass hp fO₂ FO₂ hFO₂ (Quotient.mk _ (γ, j₂)) =
          fixedPointClass hp example2Map example2Lift hproj (Quotient.mk _ (γ, 2)) := by
        rw [fixedPointClass_mk, fixedPointClass_mk]
        congr 1; ext x; simp only [Set.mem_ofPred_eq, liftFactorMap_apply]
        change γ.1 * example2Lift x (eO₂ j₂).1 = x ↔ γ.1 * example2Lift x 2 = x
        rw [heO₂_j₂]
      have hiso := Dynamics.isIsolatedFixedPointSubset_fixedPointClass hp fO₂ FO₂ hFO₂
        (Quotient.mk _ (γ, j₂))
      have hsub : UnorderedConfigurationSpace.IsSubmap fO₂ example2Map :=
        isSubmap_irreducibleSubmap hp example2Map example2Lift hproj O₂
      rw [← hset_eq, fixedPointClass_def,
        ← (Dynamics.multivaluedFixedPointIndex_eq_of_isSubmap hsub hiso).2, ← fixedPointClass_def]
      exact hzero_O₂ (Quotient.mk _ (γ, j₂))
    -- Every essential class is contained in `{{p(0,0)}, {p(0,1/2)}}`, and since `N(g) = 2` and the
    -- two singletons are distinct, equality holds!
    let Ess := {C : Set Torus2 |
      ∃ c : Quotient (liftFactorSetoid hp example2Map example2Lift hproj),
        C = fixedPointClass hp example2Map example2Lift hproj c ∧
        Dynamics.multivaluedFixedPointIndex example2Map C ≠ 0}
    have hsub_ess : Ess ⊆ {{mkTorusPt 0 0}, {mkTorusPt 0 (1 / 2)}} := by
      rintro C ⟨c, rfl, hne0⟩
      induction c using Quotient.inductionOn with | h ai => ?_
      rcases ai with ⟨γ, i⟩
      have hi2 : i ≠ 2 := fun hi ↦ hne0 (hi ▸ hidx_2_zero γ)
      exact hcls01 γ i hi2
    have hcard_ess : Ess.ncard = 2 := by
      let S_ess := {c : Quotient (liftFactorSetoid hp example2Map example2Lift hproj) //
        Dynamics.multivaluedFixedPointIndex example2Map
          (fixedPointClass hp example2Map example2Lift hproj c) ≠ 0}
      have _ := Dynamics.finite_essentialFixedPointClass hp example2Map example2Lift hproj
      have hbij : Set.BijOn (fun c : S_ess ↦ fixedPointClass hp example2Map example2Lift hproj c.1)
          (Set.univ : Set S_ess) Ess := by
        refine ⟨fun c _ ↦ ⟨c.1, rfl, c.2⟩, fun c₁ _ c₂ _ hEq ↦ Subtype.ext ?_,
          fun C ⟨c, hc, hne⟩ ↦ ⟨⟨c, hc ▸ hne⟩, Set.mem_univ _, hc.symm⟩⟩
        by_contra hne
        have hdisj := pairwise_disjoint_fixedPointClass hp example2Map example2Lift hproj hne
        obtain ⟨y, hy⟩ := Dynamics.nonempty_of_multivaluedFixedPointIndex_ne_zero c₁.2
        dsimp only at hEq
        exact Set.disjoint_left.mp hdisj hy (hEq ▸ hy)
      have hncard_univ : (Set.univ : Set S_ess).ncard = 2 := by
        rw [Set.ncard_univ, ← nielsenNumber_eq_card_essentialFixedPointClass hp example2Map
          example2Lift hproj, hN_eq]
      rw [← hbij.ncard_eq, hncard_univ]
    have hfin_two : ({{mkTorusPt 0 0}, {mkTorusPt 0 (1 / 2)}} : Set (Set Torus2)).Finite := by simp
    have hle_two : ({{mkTorusPt 0 0}, {mkTorusPt 0 (1 / 2)}} : Set (Set Torus2)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    exact Set.eq_of_subset_of_ncard_le hsub_ess (hle_two.trans_eq hcard_ess.symm) hfin_two
  exact ⟨haff, hfix_set, hfix_inf, hR_eq, hN_eq, hess_eq⟩

end Example2

/-! ### 4. Non-Abelian Heisenberg Nilmanifold Witness -/

section HeisenbergWitness

/-- Homeomorphism $\mathrm{Heis}_3(\mathbb{R}) \simeq_{\mathrm{top}} \mathbb{R}^3$ equipping the
real Heisenberg group with its singleton smooth chart. -/
noncomputable def heisHomeoEuc : TauCeti.HeisenbergGroup ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  let eFin : (ℝ × ℝ × ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun f ↦ by ext i; fin_cases i <;> simp
      continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
      continuous_invFun := by fun_prop }
  TauCeti.HeisenbergGroup.homeomorphProd.trans
    (eFin.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toHomeomorph)

noncomputable instance instChartedSpaceHeisenbergReal :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (TauCeti.HeisenbergGroup ℝ) :=
  heisHomeoEuc.isOpenEmbedding.singletonChartedSpace

instance instSimplyConnectedHeisenbergReal : SimplyConnectedSpace (TauCeti.HeisenbergGroup ℝ) := by
  have : ContractibleSpace (EuclideanSpace ℝ (Fin 3)) :=
    (contractible_iff_id_nullhomotopic _).mpr ⟨0, ⟨{
      toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2, continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩⟩
  exact heisHomeoEuc.toHomotopyEquiv.simplyConnectedSpace

instance instIsNilpotentHeisenbergReal : Group.IsNilpotent (TauCeti.HeisenbergGroup ℝ) :=
  ⟨2, eq_top_iff.mpr fun u _ ↦ Subgroup.mem_upperCentralSeries_succ_iff.mpr fun y ↦
    Subgroup.mem_upperCentralSeries_succ_iff.mpr fun w ↦ by
      rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
        commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp (TauCeti.HeisenbergGroup.zAxis_le_center
        (TauCeti.HeisenbergGroup.commutatorElement_mem_zAxis u y)) w).symm⟩

noncomputable instance instLieGroupHeisenbergReal :
    LieGroup (𝓡 3) ∞ (TauCeti.HeisenbergGroup ℝ) := by
  let _ : IsManifold (𝓡 3) ∞ (TauCeti.HeisenbergGroup ℝ) :=
    heisHomeoEuc.isOpenEmbedding.isManifold_singleton
  let cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hchart : ContMDiff (𝓡 3) (𝓡 3) ∞ heisHomeoEuc :=
    contMDiff_isOpenEmbedding (I := 𝓡 3) heisHomeoEuc.isOpenEmbedding
  have hchart_symm : ContMDiff (𝓡 3) (𝓡 3) ∞ heisHomeoEuc.symm :=
    ((contMDiffOn_isOpenEmbedding_symm (I := 𝓡 3)
      heisHomeoEuc.isOpenEmbedding).comp_contMDiff contMDiff_id fun p ↦
        heisHomeoEuc.surjective p).congr fun p ↦ (heisHomeoEuc.injective (by
      change heisHomeoEuc ((heisHomeoEuc.isOpenEmbedding.toOpenPartialHomeomorph
        heisHomeoEuc).symm p) = heisHomeoEuc (heisHomeoEuc.symm p)
      rw [Homeomorph.apply_symm_apply]
      exact heisHomeoEuc.isOpenEmbedding.toOpenPartialHomeomorph_right_inv _
        (heisHomeoEuc.surjective p))).symm
  have hL : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun u : TauCeti.HeisenbergGroup ℝ ↦ ![u.x, u.y, u.z]) :=
    ((cle.contDiff (n := ∞)).contMDiff.comp hchart).congr fun u ↦ by
      ext i; fin_cases i <;>
        simp [heisHomeoEuc, cle, TauCeti.HeisenbergGroup.homeomorphProd_apply]
  have hR : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞
      (fun f : Fin 3 → ℝ ↦ (⟨f 0, f 1, f 2⟩ : TauCeti.HeisenbergGroup ℝ)) :=
    (hchart_symm.comp (cle.symm.contDiff (n := ∞)).contMDiff).congr fun f ↦
      heisHomeoEuc.injective (by
        rw [Function.comp_apply, Homeomorph.apply_symm_apply]
        ext i; fin_cases i <;>
          simp [heisHomeoEuc, cle, TauCeti.HeisenbergGroup.homeomorphProd_apply])
  have hx0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ TauCeti.HeisenbergGroup.x :=
    (contDiff_apply (𝕜 := ℝ) (n := ∞) (F' := fun _ : Fin 3 ↦ ℝ) 0).contMDiff.comp hL
  have hy0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ TauCeti.HeisenbergGroup.y :=
    (contDiff_apply (𝕜 := ℝ) (n := ∞) (F' := fun _ : Fin 3 ↦ ℝ) 1).contMDiff.comp hL
  have hz0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ TauCeti.HeisenbergGroup.z :=
    (contDiff_apply (𝕜 := ℝ) (n := ∞) (F' := fun _ : Fin 3 ↦ ℝ) 2).contMDiff.comp hL
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · let g_mul : TauCeti.HeisenbergGroup ℝ × TauCeti.HeisenbergGroup ℝ → Fin 3 → ℝ :=
      fun ab ↦ ![ab.1.x + ab.2.x, ab.1.y + ab.2.y, (ab.1.z + ab.2.z) + ab.1.x • ab.2.y]
    have hg_mul : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ g_mul := by
      rw [contMDiff_pi_module_iff]
      intro i; fin_cases i
      · exact (hx0.comp contMDiff_fst).add (hx0.comp contMDiff_snd)
      · exact (hy0.comp contMDiff_fst).add (hy0.comp contMDiff_snd)
      · exact ((hz0.comp contMDiff_fst).add (hz0.comp contMDiff_snd)).add
          ((hx0.comp contMDiff_fst).smul (hy0.comp contMDiff_snd))
    exact (hR.comp hg_mul).congr fun ab ↦ by
      ext
      · exact TauCeti.HeisenbergGroup.mul_x _ _
      · exact TauCeti.HeisenbergGroup.mul_y _ _
      · dsimp only [Function.comp_apply, g_mul, smul_eq_mul]
        exact TauCeti.HeisenbergGroup.mul_z _ _
  · let g_inv : TauCeti.HeisenbergGroup ℝ → Fin 3 → ℝ :=
      fun a ↦ ![-a.x, -a.y, -a.z + a.x • a.y]
    have hg_inv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ g_inv := by
      rw [contMDiff_pi_module_iff]
      intro i; fin_cases i
      · exact hx0.neg
      · exact hy0.neg
      · exact hz0.neg.add (hx0.smul hy0)
    exact (hR.comp hg_inv).congr fun a ↦ by
      ext
      · exact TauCeti.HeisenbergGroup.inv_x _
      · exact TauCeti.HeisenbergGroup.inv_y _
      · dsimp only [Function.comp_apply, g_inv, smul_eq_mul]
        exact TauCeti.HeisenbergGroup.inv_z _

/-- Non-commutativity of the real Heisenberg Lie group $\mathrm{Heis}_3(\mathbb{R})$. -/
theorem not_isMulCommutative_heisenbergReal :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℝ) := fun h ↦ by
  have hc := isMulCommutative_iff.mp h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  have hz := congrArg TauCeti.HeisenbergGroup.z hc
  norm_num [TauCeti.HeisenbergGroup.mul_z] at hz

/-- Smooth Lie-group endomorphism $\psi(x, y, z) = (-2x, -y, 2z)$ of
$\mathrm{Heis}_3(\mathbb{R})$. -/
def heisEnd : TauCeti.HeisenbergGroup ℝ →* TauCeti.HeisenbergGroup ℝ where
  toFun u := ⟨-2 * u.x, -u.y, 2 * u.z⟩
  map_one' := by
    ext <;> simp [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
      TauCeti.HeisenbergGroup.one_z]
  map_mul' a b := by
    ext <;> simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z] <;> ring

theorem continuous_heisEnd : Continuous heisEnd := by
  rw [TauCeti.HeisenbergGroup.homeomorphProd.isInducing.continuous_iff]
  have hfn : (TauCeti.HeisenbergGroup.homeomorphProd ∘ heisEnd) =
      fun u : TauCeti.HeisenbergGroup ℝ ↦ (-2 * u.x, -u.y, 2 * u.z) :=
    funext fun u ↦ by simp [TauCeti.HeisenbergGroup.homeomorphProd_apply, heisEnd]
  rw [hfn]
  fun_prop

/-- Translations $g_1 = 1$, $g_2 = (0, 0, 1/2) \in Z(\mathrm{Heis}_3(\mathbb{R}))$. -/
noncomputable def heisTrans : Fin 2 → TauCeti.HeisenbergGroup ℝ
  | ⟨0, _⟩ => ⟨0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, 1 / 2⟩

/-- Basic lifting $\bar{h}^* : \mathrm{Heis}_3(\mathbb{R}) \to F_2(\mathrm{Heis}_3(\mathbb{R}),
\mathrm{Heis}_3(\mathbb{Z}))$. -/
noncomputable def heisLift :
    C(TauCeti.HeisenbergGroup ℝ,
      orbitConfigSpace (nilmanifoldProj TauCeti.HeisenbergGroup.intSubgroup) 2) :=
  ⟨fun u ↦ ⟨fun i ↦ heisTrans i * heisEnd u, fun i j hEq ↦ by
      by_contra hne
      obtain ⟨γ, hγ, hmul⟩ := LieGroup.Nilmanifold.mk_eq_mk_iff.mp hEq
      obtain ⟨a, b, c, rfl⟩ := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp hγ
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · have hx := congrArg TauCeti.HeisenbergGroup.x hmul
        have hz := congrArg TauCeti.HeisenbergGroup.z hmul
        simp only [heisTrans, heisEnd, MonoidHom.coe_mk, OneHom.coe_mk,
          TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_z] at hx hz
        have ha0 : (a : ℝ) = 0 := by linarith
        exact half_not_int ⟨c, by rw [ha0] at hz; linarith⟩
      · have hx := congrArg TauCeti.HeisenbergGroup.x hmul.symm
        have hz := congrArg TauCeti.HeisenbergGroup.z hmul.symm
        simp only [heisTrans, heisEnd, MonoidHom.coe_mk, OneHom.coe_mk,
          TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_z] at hx hz
        have ha0 : (a : ℝ) = 0 := by linarith
        exact half_not_int ⟨-c, by push_cast; rw [ha0] at hz; linarith⟩
      · exact hne rfl⟩,
    CoveringOrbitConfigurationSpace.continuous_iff.mpr fun _ ↦
      continuous_const.mul continuous_heisEnd⟩

theorem heisLift_equivariant (γ : TauCeti.HeisenbergGroup.intSubgroup)
    (u : TauCeti.HeisenbergGroup ℝ) :
    (heisLift (γ.1 * u)).proj = (heisLift u).proj := by
  apply UnorderedConfigurationSpace.support_ext
  rw [support_proj, support_proj]
  obtain ⟨a, b, c, hγ⟩ := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp γ.2
  let δ : TauCeti.HeisenbergGroup ℝ := ⟨(-2 * a : ℤ), (-b : ℤ), (2 * c : ℤ)⟩
  have hδ_mem : δ ∈ TauCeti.HeisenbergGroup.intSubgroup :=
    TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr ⟨-2 * a, -b, 2 * c, rfl⟩
  have hpt : ∀ i : Fin 2,
      nilmanifoldProj TauCeti.HeisenbergGroup.intSubgroup (heisLift (γ.1 * u) i) =
        nilmanifoldProj TauCeti.HeisenbergGroup.intSubgroup (heisLift u i) := fun i ↦ by
    refine LieGroup.Nilmanifold.mk_eq_mk_iff.mpr ⟨δ, hδ_mem, ?_⟩
    change heisTrans i * heisEnd (γ.1 * u) = δ * (heisTrans i * heisEnd u)
    rw [hγ]
    fin_cases i <;> ext <;>
      simp [heisTrans, heisEnd, δ, TauCeti.HeisenbergGroup.mul_x,
        TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.mul_z] <;> ring
  ext y; simp [hpt]

/-- Non-abelian affine $2$-valued map $h$ on the Heisenberg nilmanifold
$\mathrm{Heis}_3(\mathbb{Z}) \backslash \mathrm{Heis}_3(\mathbb{R})$. -/
noncomputable def heisenbergAffineMap :
    nValuedMap (NilmanifoldSpace TauCeti.HeisenbergGroup.intSubgroup) 2 :=
  descendOrbitLift TauCeti.HeisenbergGroup.intSubgroup heisLift heisLift_equivariant

/-- **Non-Abelian Heisenberg Nilmanifold Witness**: `heisenbergAffineMap` is an affine
$2$-valued map on the non-abelian $3$-dimensional Heisenberg nilmanifold
$\mathrm{Heis}_3(\mathbb{Z}) \backslash \mathrm{Heis}_3(\mathbb{R})$ with finite nonzero
Reidemeister and Nielsen numbers $R(h) = 12$ and $N(h) = 12$. -/
theorem thm_heisenberg_nonabelian_witness :
    let N := TauCeti.HeisenbergGroup.intSubgroup
    let _ : IsTopologicalGroup (TauCeti.HeisenbergGroup ℝ) :=
      topologicalGroup_of_lieGroup (𝓡 3) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℝ) ∧
      IsAffineNValuedMap 3 N heisenbergAffineMap ∧
      reidemeisterNumber hp heisenbergAffineMap = 12 ∧
      nielsenNumber hp heisenbergAffineMap = 12 := by
  dsimp only
  let N := TauCeti.HeisenbergGroup.intSubgroup
  let _ : IsTopologicalGroup (TauCeti.HeisenbergGroup ℝ) :=
    topologicalGroup_of_lieGroup (𝓡 3) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  have hproj : proj ∘ heisLift = heisenbergAffineMap ∘ nilmanifoldProj N := rfl
  have haff : IsAffineNValuedMap 3 N heisenbergAffineMap :=
    ⟨heisLift, hproj, fun i ↦ (isLieGroupAffineMap_iff_continuous 3 _).mpr
      ⟨heisTrans i, heisEnd, continuous_heisEnd, fun _ ↦ rfl⟩⟩
  -- Stabilizer of branch `0` is all of `N` (index `1`) and `deckFactorHom ... 0` has `R = 6`
  have hperm0 : ∀ γ : N, deckPermHom hp heisenbergAffineMap heisLift hproj γ 0 = 0 := fun γ ↦ by
    obtain ⟨a, b, c, hγ⟩ := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp γ.2
    let δ : N := ⟨⟨(-2 * a : ℤ), (-b : ℤ), (2 * c : ℤ)⟩,
      TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr ⟨-2 * a, -b, 2 * c, rfl⟩⟩
    have hdeck := liftFactor_comp_deck hp heisenbergAffineMap heisLift hproj 0 γ 1
    simp only [liftFactorMap_apply, one_smul] at hdeck
    change heisLift (γ.1 * 1) 0 = (deckFactorMap hp heisenbergAffineMap heisLift hproj 0 γ).1 *
      heisLift 1 ((deckPermHom hp heisenbergAffineMap heisLift hproj γ)⁻¹ 0) at hdeck
    have h0_val : heisLift (γ.1 * 1) 0 = δ.1 * heisLift 1 0 := by
      change heisTrans 0 * heisEnd (γ.1 * 1) = δ.1 * (heisTrans 0 * heisEnd 1)
      rw [mul_one, hγ, map_one]; ext <;>
        simp [heisTrans, heisEnd, δ, TauCeti.HeisenbergGroup.mul_x,
          TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.mul_z]
    have hp_eq : nilmanifoldProj N
        (heisLift 1 ((deckPermHom hp heisenbergAffineMap heisLift hproj γ)⁻¹ 0)) =
        nilmanifoldProj N (heisLift 1 0) := by
      have hproj_mul : ∀ {g : TauCeti.HeisenbergGroup ℝ}, g ∈ N →
          ∀ x : TauCeti.HeisenbergGroup ℝ, nilmanifoldProj N (g * x) = nilmanifoldProj N x :=
        fun hg x ↦ LieGroup.Nilmanifold.mk_mul_mem hg x
      have h1 := congrArg (nilmanifoldProj N) (hdeck.symm.trans h0_val)
      rw [hproj_mul (deckFactorMap hp heisenbergAffineMap heisLift hproj 0 γ).2,
        hproj_mul δ.2] at h1
      exact h1
    have hinj := (heisLift 1).injective_comp hp_eq
    exact (Equiv.Perm.inv_eq_iff_eq.mp hinj).symm
  have hstab_top : sigmaStabilizer hp heisenbergAffineMap heisLift hproj 0 = ⊤ :=
    eq_top_iff.mpr fun γ _ ↦ (mem_sigmaStabilizer_iff hp _ _ _ 0 γ).mpr (hperm0 γ)
  have hidx1 : (sigmaStabilizer hp heisenbergAffineMap heisLift hproj 0).index = 1 := by
    rw [hstab_top, Subgroup.index_top]
  -- Explicit bijection `TwistedConj.Quotient (deckFactorHom ... 0) ≃ ZMod 3 × ZMod 2` (card 6)
  let ϕ₀ := deckFactorHom hp heisenbergAffineMap heisLift hproj 0
  have hϕ₀_val : ∀ s : sigmaStabilizer hp heisenbergAffineMap heisLift hproj 0,
      (ϕ₀ s).1 = heisEnd s.1.1 := fun s ↦ by
    rw [deckFactorHom_eq_conj_affine N heisenbergAffineMap heisLift hproj 0 (fun _ ↦ rfl) s]
    have h1 : heisTrans 0 = 1 := by
      ext <;> simp [heisTrans, TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
        TauCeti.HeisenbergGroup.one_z]
    rw [h1, one_mul, inv_one, mul_one]
  let eZ : TauCeti.HeisenbergGroup ℤ ≃* N :=
    { toFun := fun z ↦ ⟨⟨z.x, z.y, z.z⟩,
        TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr ⟨z.x, z.y, z.z, rfl⟩⟩
      invFun := fun n ↦
        let h := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp n.2
        ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
      left_inv := fun z ↦ by
        dsimp only
        have hm := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mpr ⟨z.x, z.y, z.z, rfl⟩
        have h :=
          (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp hm).choose_spec.choose_spec.choose_spec
        ext
        · exact Int.cast_injective (congrArg TauCeti.HeisenbergGroup.x h).symm
        · exact Int.cast_injective (congrArg TauCeti.HeisenbergGroup.y h).symm
        · exact Int.cast_injective (congrArg TauCeti.HeisenbergGroup.z h).symm
      right_inv := fun n ↦ Subtype.ext <|
        (TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp
          n.2).choose_spec.choose_spec.choose_spec.symm
      map_mul' := fun a b ↦ Subtype.ext (by
        ext <;> simp [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z]) }
  let modMap : Group.TwistedConj.Quotient ϕ₀ → ZMod 3 × ZMod 2 :=
    Quotient.lift (fun n ↦ (((eZ.symm n).x : ZMod 3), ((eZ.symm n).y : ZMod 2))) fun n₁ n₂ hr ↦ by
      obtain ⟨s, hs⟩ := hr
      have hval : n₁.1 = s.1.1 * n₂.1 * (heisEnd s.1.1)⁻¹ := by
        have h1 := congrArg Subtype.val hs
        simp only [map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, hϕ₀_val s] at h1
        exact h1
      have hn₁ : n₁.1 = ⟨(eZ.symm n₁).x, (eZ.symm n₁).y, (eZ.symm n₁).z⟩ :=
        congrArg Subtype.val (eZ.apply_symm_apply n₁).symm
      have hn₂ : n₂.1 = ⟨(eZ.symm n₂).x, (eZ.symm n₂).y, (eZ.symm n₂).z⟩ :=
        congrArg Subtype.val (eZ.apply_symm_apply n₂).symm
      have hsZ : s.1.1 = ⟨(eZ.symm s.1).x, (eZ.symm s.1).y, (eZ.symm s.1).z⟩ :=
        congrArg Subtype.val (eZ.apply_symm_apply s.1).symm
      have hx : (eZ.symm n₁).x = (eZ.symm n₂).x + 3 * (eZ.symm s.1).x := by
        have hxR := congrArg TauCeti.HeisenbergGroup.x hval
        rw [hn₁, hn₂, hsZ] at hxR
        simp only [heisEnd, MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.HeisenbergGroup.inv_x,
          TauCeti.HeisenbergGroup.mul_x] at hxR
        exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      have hy : (eZ.symm n₁).y = (eZ.symm n₂).y + 2 * (eZ.symm s.1).y := by
        have hyR := congrArg TauCeti.HeisenbergGroup.y hval
        rw [hn₁, hn₂, hsZ] at hyR
        simp only [heisEnd, MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.HeisenbergGroup.inv_y,
          TauCeti.HeisenbergGroup.mul_y] at hyR
        exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      ext
      · rw [hx]; push_cast; rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
      · rw [hy]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
  have hmod_bij : Function.Bijective modMap := by
    refine ⟨fun q₁ q₂ hEq ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn with | h n₁ => ?_
      induction q₂ using Quotient.inductionOn with | h n₂ => ?_
      have hx3 : (3 : ℤ) ∣ (eZ.symm n₁).x - (eZ.symm n₂).x := by
        change ((3 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        exact congrArg Prod.fst hEq
      have hy2 : (2 : ℤ) ∣ (eZ.symm n₁).y - (eZ.symm n₂).y := by
        change ((2 : ℕ) : ℤ) ∣ _
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        exact congrArg Prod.snd hEq
      obtain ⟨qa, hqa⟩ := hx3
      obtain ⟨qb, hqb⟩ := hy2
      let w : TauCeti.HeisenbergGroup ℝ :=
        (eZ ⟨qa, qb, 0⟩).1 * n₂.1 * (heisEnd (eZ ⟨qa, qb, 0⟩).1)⁻¹
      have heZ_ab : (eZ ⟨qa, qb, 0⟩).1 = ⟨qa, qb, 0⟩ := by ext <;> simp [eZ]
      have hw_x : w.x = ((eZ.symm n₁).x : ℝ) := by
        have hn₂ : n₂.1 = ⟨(eZ.symm n₂).x, (eZ.symm n₂).y, (eZ.symm n₂).z⟩ :=
          congrArg Subtype.val (eZ.apply_symm_apply n₂).symm
        dsimp only [w, heisEnd, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [heZ_ab, hn₂]; simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.inv_x]
        have hqaR : ((eZ.symm n₁).x : ℝ) - ((eZ.symm n₂).x : ℝ) = 3 * (qa : ℝ) := by
          exact_mod_cast hqa
        linarith
      have hw_y : w.y = ((eZ.symm n₁).y : ℝ) := by
        have hn₂ : n₂.1 = ⟨(eZ.symm n₂).x, (eZ.symm n₂).y, (eZ.symm n₂).z⟩ :=
          congrArg Subtype.val (eZ.apply_symm_apply n₂).symm
        dsimp only [w, heisEnd, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [heZ_ab, hn₂]; simp only [TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.inv_y]
        have hqbR : ((eZ.symm n₁).y : ℝ) - ((eZ.symm n₂).y : ℝ) = 2 * (qb : ℝ) := by
          exact_mod_cast hqb
        linarith
      have hw_mem : w ∈ N := by
        have hn₂ : n₂.1 = ⟨(eZ.symm n₂).x, (eZ.symm n₂).y, (eZ.symm n₂).z⟩ :=
          congrArg Subtype.val (eZ.apply_symm_apply n₂).symm
        rw [TauCeti.HeisenbergGroup.mem_intSubgroup_iff]
        refine ⟨(eZ.symm n₁).x, (eZ.symm n₁).y,
          (eZ.symm n₂).z + qa * (eZ.symm n₂).y + 2 * qa * qb +
            ((eZ.symm n₂).x + qa) * qb, ?_⟩
        ext
        · exact hw_x
        · exact hw_y
        · dsimp only [w, heisEnd, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [heZ_ab, hn₂]; simp only [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_x,
            TauCeti.HeisenbergGroup.inv_z, TauCeti.HeisenbergGroup.inv_y]
          push_cast; ring
      obtain ⟨_, _, wz, hwz⟩ := TauCeti.HeisenbergGroup.mem_intSubgroup_iff.mp hw_mem
      have hwz_z : w.z = (wz : ℝ) := congrArg TauCeti.HeisenbergGroup.z hwz
      let qc : ℤ := wz - (eZ.symm n₁).z
      let γN : N := eZ ⟨0, 0, qc⟩ * eZ ⟨qa, qb, 0⟩
      let s : sigmaStabilizer hp heisenbergAffineMap heisLift hproj 0 :=
        ⟨γN, hstab_top.symm ▸ Subgroup.mem_top γN⟩
      refine Quotient.sound ⟨s, Subtype.ext ?_⟩
      simp only [map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, hϕ₀_val s]
      change n₁.1 = γN.1 * n₂.1 * (heisEnd γN.1)⁻¹
      have hn₁ : n₁.1 = ⟨(eZ.symm n₁).x, (eZ.symm n₁).y, (eZ.symm n₁).z⟩ :=
        congrArg Subtype.val (eZ.apply_symm_apply n₁).symm
      have hc_mul : γN.1 * n₂.1 * (heisEnd γN.1)⁻¹ =
          (eZ ⟨0, 0, qc⟩).1 * w * (heisEnd (eZ ⟨0, 0, qc⟩).1)⁻¹ := by
        simp only [γN, Subgroup.coe_mul, map_mul, mul_inv_rev, w]
        group
      have heZ_c : (eZ ⟨0, 0, qc⟩).1 = ⟨0, 0, qc⟩ := by ext <;> simp [eZ]
      rw [hc_mul, hn₁, heZ_c]
      ext
      · simp [heisEnd, hw_x, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.inv_x]
      · simp [heisEnd, hw_y, TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.inv_y]
      · simp only [heisEnd, MonoidHom.coe_mk, OneHom.coe_mk,
          TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_x,
          TauCeti.HeisenbergGroup.inv_z, TauCeti.HeisenbergGroup.inv_y, hwz_z, qc]
        push_cast; ring
    · refine ⟨Quotient.mk _ (eZ ⟨u.val, v.val, 0⟩), ?_⟩
      dsimp only [modMap, Quotient.lift_mk]
      rw [eZ.symm_apply_apply]
      ext <;> simp
  have hR0_eq6 : Group.reidemeisterNumber ϕ₀ = 6 := by
    rw [Group.reidemeisterNumber_def, ENat.card_congr (Equiv.ofBijective modMap hmod_bij),
      ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card]
    rfl
  -- Combine with Theorem 5.5(1) and Theorem 6.13 to get `R(h) = 12` and `N(h) = 12`
  have hR_part1 := (thm_affine_reidemeisterNumber (d := 3) N heisenbergAffineMap heisLift hproj
    heisTrans (fun _ ↦ heisEnd) (fun _ ↦ continuous_heisEnd) (fun _ _ ↦ rfl)).1 0
  change (Group.reidemeisterNumber ϕ₀).toENNReal = _ at hR_part1
  rw [hR0_eq6, hidx1, Nat.cast_one, one_mul] at hR_part1
  obtain ⟨hR_tot, _, hRN⟩ := thm_main_affine_reidemeister_and_nielsen (d := 3) N
    heisenbergAffineMap heisLift hproj heisTrans (fun _ ↦ heisEnd) (fun _ ↦ continuous_heisEnd)
    (fun _ _ ↦ rfl)
  rw [Fin.sum_univ_two, ← hR_part1] at hR_tot
  have hR12 : reidemeisterNumber hp heisenbergAffineMap = 12 := by
    rw [show (6 : ℕ∞).toENNReal + (6 : ℕ∞).toENNReal = (12 : ℕ∞).toENNReal by
      rw [← ENat.toENNReal_add]; rfl] at hR_tot
    exact ENat.toENNReal_inj.mp hR_tot
  have hN12 : nielsenNumber hp heisenbergAffineMap = 12 := by
    have h := hRN (by rw [hR12]; exact WithTop.coe_ne_top)
    rw [hR12] at h
    exact WithTop.coe_injective h.symm
  exact ⟨not_isMulCommutative_heisenbergReal, haff, hR12, hN12⟩

end HeisenbergWitness

end Papers.arxiv_2304_04438
