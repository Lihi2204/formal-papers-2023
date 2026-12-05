module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, João Augusto
   Navarro Cossich, Alexandre José Santana, "The chain control set of discrete-time linear
   systems on the affine two-dimensional Lie group", arXiv:2304.08705 (v4),
   https://arxiv.org/abs/2304.08705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08705.GeneralControlSystems
public import Papers.arxiv_2304_08705.AffineLieGroup
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete-Time Linear Control Systems on $\mathrm{Aff}(2,\mathbb{R})_+$

This module formalizes Section 3 of Cavalheiro, Cossich, and Santana (`arXiv:2304.08705v4`,
`elsarticle-template-num.tex`) on `AffTwoPos`: the group automorphisms `affEndo`, transition steps
`affStep`, their continuity and $C^\infty$ diffeomorphism properties on the $2$-dimensional real
Lie group `AffTwoPos`, the fiber-preserving specialization $h \equiv 1$ (`affFiberStep`), explicit
trajectory rollout via `affFiberSum`, extremal drift bounds `minDrift` and `maxDrift` over compact
connected control spaces, Proposition 5 (`prop52_biTrajectory_affStep`), and non-accessibility when
$h \equiv 1$. All results are proved under standard Lean axioms.
-/

open Filter PaperLib Set TopologicalSpace
open scoped ContDiff Manifold Topology

public section

namespace Papers.arxiv_2304_08705

/-! ### 1. Group automorphisms and linear transition steps on `AffTwoPos` -/

/-- The family of group automorphisms $f_0(x, y) = (x, a(x - 1) + d y)$ of `AffTwoPos` for
$d \neq 0$. -/
noncomputable def affEndo (a d : ℝ) (hd : d ≠ 0) : AffTwoPos ≃* AffTwoPos where
  toFun p := ⟨p.1, a * (p.1.1 - 1) + d * p.2⟩
  invFun p := ⟨p.1, (p.2 - a * (p.1.1 - 1)) / d⟩
  left_inv p := by
    refine affTwoPos_ext rfl ?_
    calc
      (a * (p.1.1 - 1) + d * p.2 - a * (p.1.1 - 1)) / d = (d * p.2) / d := by ring
      _ = p.2 := mul_div_cancel_left₀ p.2 hd
  right_inv p := by
    refine affTwoPos_ext rfl ?_
    calc
      a * (p.1.1 - 1) + d * ((p.2 - a * (p.1.1 - 1)) / d)
          = a * (p.1.1 - 1) + (p.2 - a * (p.1.1 - 1)) := by rw [mul_div_cancel₀ _ hd]
      _ = p.2 := by ring
  map_mul' p q := by
    refine affTwoPos_ext rfl ?_
    simp only [mul_fst_val, mul_snd]
    ring

/-- Forward evaluation of `affEndo`. -/
@[simp] theorem affEndo_apply (a d : ℝ) (hd : d ≠ 0) (p : AffTwoPos) :
    affEndo a d hd p = ⟨p.1, a * (p.1.1 - 1) + d * p.2⟩ := by rfl

/-- Inverse evaluation of `affEndo`. -/
@[simp] theorem affEndo_symm_apply (a d : ℝ) (hd : d ≠ 0) (p : AffTwoPos) :
    (affEndo a d hd).symm p = ⟨p.1, (p.2 - a * (p.1.1 - 1)) / d⟩ := by rfl

/-- One-step transition equivalence $f_u(x, y) = (h(u) x, a(x - 1) + d y + g(u) x)$ of a
discrete-time linear system on `AffTwoPos` with $d \neq 0$. -/
noncomputable def affStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal) (g : U → ℝ)
    (u : U) : AffTwoPos ≃ AffTwoPos where
  toFun p := ⟨h u * p.1, a * (p.1.1 - 1) + d * p.2 + g u * p.1.1⟩
  invFun p :=
    ⟨(h u)⁻¹ * p.1,
      (-a / d) * (((h u)⁻¹ * p.1).1 - 1) + (1 / d) * (p.2 - g u * ((h u)⁻¹ * p.1).1)⟩
  left_inv p := by
    refine affTwoPos_ext (inv_mul_cancel_left₀ (h u).2.ne' p.1.1) ?_
    have hx : (((h u)⁻¹ * (h u * p.1) : PosReal)).1 = p.1.1 :=
      inv_mul_cancel_left₀ (h u).2.ne' p.1.1
    simp only [hx]
    have hd1 : d * (-a / d) = -a := mul_div_cancel₀ (-a) hd
    have hd2 : d * (1 / d) = 1 := mul_div_cancel₀ (1 : ℝ) hd
    linear_combination (p.1.1 - 1) * hd1 + (a * (p.1.1 - 1) + p.2) * hd2
  right_inv p := by
    refine affTwoPos_ext (mul_inv_cancel_left₀ (h u).2.ne' p.1.1) ?_
    have hx : (((h u)⁻¹ * p.1 : PosReal)).1 = (h u).1⁻¹ * p.1.1 := rfl
    simp only [hx]
    have hd1 : d * (-a / d) = -a := mul_div_cancel₀ (-a) hd
    have hd2 : d * (1 / d) = 1 := mul_div_cancel₀ (1 : ℝ) hd
    linear_combination ((h u).1⁻¹ * p.1.1 - 1) * hd1 +
      (p.2 - g u * ((h u).1⁻¹ * p.1.1)) * hd2

/-- Forward evaluation of `affStep`. -/
@[simp] theorem affStep_apply {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal) (g : U → ℝ)
    (u : U) (p : AffTwoPos) :
    affStep a d hd h g u p = ⟨h u * p.1, a * (p.1.1 - 1) + d * p.2 + g u * p.1.1⟩ := by rfl

/-- Inverse evaluation of `affStep`. -/
@[simp] theorem affStep_symm_apply {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal) (g : U → ℝ)
    (u : U) (p : AffTwoPos) :
    (affStep a d hd h g u).symm p =
      ⟨(h u)⁻¹ * p.1,
        (-a / d) * (((h u)⁻¹ * p.1).1 - 1) + (1 / d) * (p.2 - g u * ((h u)⁻¹ * p.1).1)⟩ := by
  rfl

/-- Left-translation factorization $f_u(p) = f_u(1) \cdot f_0(p)$ of the linear system on
`AffTwoPos`. -/
theorem affStep_eq_mul_affEndo {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal)
    (g : U → ℝ) (u : U) (p : AffTwoPos) :
    affStep a d hd h g u p = affStep a d hd h g u 1 * affEndo a d hd p := by
  refine affTwoPos_ext ?_ ?_
  · simp
  · simp only [affStep_apply, affEndo_apply, mul_snd, one_fst_val, one_snd]
    ring

/-- At $u = 0$ with $h(0) = 1$ and $g(0) = 0$, `affStep` coincides with the automorphism
`affEndo`. -/
theorem affStep_zero_eq_affEndo {U : Type*} [Zero U] (a d : ℝ) (hd : d ≠ 0)
    (h : U → PosReal) (g : U → ℝ) (hh : h 0 = 1) (hg : g 0 = 0) (p : AffTwoPos) :
    affStep a d hd h g 0 p = affEndo a d hd p := by
  refine affTwoPos_ext ?_ ?_
  · simp [hh]
  · simp [hg]

/-! ### 2. Continuity and $C^\infty$ diffeomorphism properties -/

/-- Continuity of `affStep a d hd h g u` on `AffTwoPos`. -/
theorem continuous_affStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal)
    (g : U → ℝ) (u : U) :
    Continuous (affStep a d hd h g u) := by
  rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
  have hx : Continuous (fun p : AffTwoPos ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_affTwoPos_fst
  refine (Continuous.subtype_mk (continuous_const.mul hx) _).prodMk ?_
  exact ((continuous_const.mul (hx.sub continuous_const)).add
    (continuous_const.mul continuous_affTwoPos_snd)).add (continuous_const.mul hx)

/-- Continuity of the inverse map `(affStep a d hd h g u).symm` on `AffTwoPos`. -/
theorem continuous_affStep_symm {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal)
    (g : U → ℝ) (u : U) :
    Continuous (affStep a d hd h g u).symm := by
  rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
  have hx : Continuous (fun p : AffTwoPos ↦ ((h u)⁻¹ * p.1).1) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_affTwoPos_fst)
  refine (Continuous.subtype_mk hx _).prodMk ?_
  exact (continuous_const.mul (hx.sub continuous_const)).add
    (continuous_const.mul (continuous_affTwoPos_snd.sub (continuous_const.mul hx)))

/-- Continuous linear embedding `(Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def toEuclideanCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_toLp 2 _

/-- Continuous linear coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

/-- Auxiliary smoothness criterion for affine maps on `AffTwoPos` in the global chart. -/
private theorem contMDiff_affine_coords (φ : AffTwoPos → AffTwoPos) (hcont : Continuous φ)
    (α β γ δ : ℝ)
    (hfst : ∀ p : AffTwoPos, (φ p).1.1 = α * p.1.1)
    (hsnd : ∀ p : AffTwoPos, (φ p).2 = β * p.1.1 + γ * p.2 + δ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ φ := by
  rw [contMDiff_iff]
  refine ⟨hcont, fun x y ↦ ?_⟩
  have hcdiff : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      toEuclideanCLM ![α * v 0, β * v 0 + γ * v 1 + δ]) := by
    have hpi : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦
        ![α * v 0, β * v 0 + γ * v 1 + δ]) := by
      refine contDiff_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact contDiff_const.mul (coordCLM 0).contDiff
      · exact ((contDiff_const.mul (coordCLM 0).contDiff).add
          (contDiff_const.mul (coordCLM 1).contDiff)).add contDiff_const
    exact toEuclideanCLM.contDiff.comp hpi
  refine hcdiff.contDiffOn.congr fun v hv ↦ ?_
  have hv0 : 0 < v 0 := hv.1.2
  change affTwoPosGlobalChart (φ (affTwoPosGlobalChart.symm v)) =
    toEuclideanCLM ![α * v 0, β * v 0 + γ * v 1 + δ]
  rw [affTwoPosGlobalChart_symm_apply hv0]
  ext i
  fin_cases i
  · exact hfst _
  · exact hsnd _

/-- Smoothness ($C^\infty$) of the group automorphism `affEndo a d hd`. -/
theorem contMDiff_affEndo (a d : ℝ) (hd : d ≠ 0) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affEndo a d hd) := by
  have hcont : Continuous (affEndo a d hd) := by
    have heq : (affEndo a d hd : AffTwoPos → AffTwoPos) =
        affStep a d hd (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 0) () :=
      funext fun p ↦ (affStep_zero_eq_affEndo a d hd (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 0)
        rfl rfl p).symm
    rw [heq]
    exact continuous_affStep a d hd (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 0) ()
  exact contMDiff_affine_coords (affEndo a d hd) hcont 1 a d (-a)
    (fun p ↦ by simp)
    (fun p ↦ by simp only [affEndo_apply]; ring)

/-- Smoothness ($C^\infty$) of the inverse group automorphism `(affEndo a d hd).symm`. -/
theorem contMDiff_affEndo_symm (a d : ℝ) (hd : d ≠ 0) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affEndo a d hd).symm := by
  have hcont : Continuous (affEndo a d hd).symm := by
    rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
    have hx : Continuous (fun p : AffTwoPos ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_affTwoPos_fst
    refine continuous_affTwoPos_fst.prodMk ?_
    exact (continuous_affTwoPos_snd.sub
      (continuous_const.mul (hx.sub continuous_const))).mul continuous_const
  exact contMDiff_affine_coords (affEndo a d hd).symm hcont 1 (-a / d) (1 / d) (a / d)
    (fun p ↦ by simp)
    (fun p ↦ by simp only [affEndo_symm_apply]; ring)

/-- Smoothness ($C^\infty$) of the one-step transition map `affStep a d hd h g u`. -/
theorem contMDiff_affStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal)
    (g : U → ℝ) (u : U) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affStep a d hd h g u) :=
  contMDiff_affine_coords (affStep a d hd h g u) (continuous_affStep a d hd h g u)
    (h u).1 (a + g u) d (-a)
    (fun p ↦ rfl)
    (fun p ↦ by simp only [affStep_apply]; ring)

/-- Smoothness ($C^\infty$) of the inverse transition map `(affStep a d hd h g u).symm`. -/
theorem contMDiff_affStep_symm {U : Type*} (a d : ℝ) (hd : d ≠ 0) (h : U → PosReal)
    (g : U → ℝ) (u : U) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affStep a d hd h g u).symm :=
  contMDiff_affine_coords (affStep a d hd h g u).symm (continuous_affStep_symm a d hd h g u)
    (h u).1⁻¹ (((-a - g u) / d) * (h u).1⁻¹) (1 / d) (a / d)
    (fun p ↦ rfl)
    (fun p ↦ by
      simp only [affStep_symm_apply]
      change (-a / d) * ((h u).1⁻¹ * p.1.1 - 1) + (1 / d) * (p.2 - g u * ((h u).1⁻¹ * p.1.1)) =
        ((-a - g u) / d * (h u).1⁻¹) * p.1.1 + 1 / d * p.2 + a / d
      ring)

/-! ### 3. Fiber-preserving specialization $h \equiv 1$ -/

/-- Fiber-preserving discrete-time linear transition $f_u(x, y) = (x, a(x - 1) + d y + g(u) x)$
obtained by specializing `affStep` to $h \equiv 1$. -/
noncomputable def affFiberStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U) :
    AffTwoPos ≃ AffTwoPos :=
  affStep a d hd (fun _ ↦ 1) g u

/-- Forward evaluation of `affFiberStep`. -/
@[simp] theorem affFiberStep_apply {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U)
    (x : PosReal) (y : ℝ) :
    affFiberStep a d hd g u ⟨x, y⟩ = ⟨x, a * (x.1 - 1) + d * y + g u * x.1⟩ :=
  affTwoPos_ext (by simp [affFiberStep]) (by simp [affFiberStep])

/-- Inverse evaluation of `affFiberStep`. -/
@[simp] theorem affFiberStep_symm_apply {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U)
    (x : PosReal) (y : ℝ) :
    (affFiberStep a d hd g u).symm ⟨x, y⟩ =
      ⟨x, (-a / d) * (x.1 - 1) + (1 / d) * (y - g u * x.1)⟩ :=
  affTwoPos_ext (by simp [affFiberStep]) (by simp [affFiberStep])

/-- Continuity of the fiber-preserving step map `affFiberStep a d hd g u`. -/
theorem continuous_affFiberStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U) :
    Continuous (affFiberStep a d hd g u) :=
  continuous_affStep a d hd (fun _ ↦ 1) g u

/-- Continuity of the inverse fiber-preserving step map `(affFiberStep a d hd g u).symm`. -/
theorem continuous_affFiberStep_symm {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U) :
    Continuous (affFiberStep a d hd g u).symm :=
  continuous_affStep_symm a d hd (fun _ ↦ 1) g u

/-- Smoothness ($C^\infty$) of `affFiberStep a d hd g u`. -/
theorem contMDiff_affFiberStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affFiberStep a d hd g u) :=
  contMDiff_affStep a d hd (fun _ ↦ 1) g u

/-- Smoothness ($C^\infty$) of `(affFiberStep a d hd g u).symm`. -/
theorem contMDiff_affFiberStep_symm {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) (u : U) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (affFiberStep a d hd g u).symm :=
  contMDiff_affStep_symm a d hd (fun _ ↦ 1) g u

/-! ### 4. Drift function, finite-horizon rollout, and geometric sums -/

/-- Single-step drift function $p(u, x) = (a + g(u)) x - a$. -/
def drift {U : Type*} (a : ℝ) (g : U → ℝ) (u : U) (x : ℝ) : ℝ :=
  (a + g u) * x - a

/-- Definitional unfolding of `drift`. -/
theorem drift_def {U : Type*} (a : ℝ) (g : U → ℝ) (u : U) (x : ℝ) :
    drift a g u x = (a + g u) * x - a := by rfl

/-- Finite-horizon weighted drift sum $\sum_{j=0}^{k-1} d^{k-1-j} ((a + g(u_j)) x - a)$. -/
def affFiberSum {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) (u : ℤ → U) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * drift a g (u j) x

/-- Definitional unfolding of `affFiberSum`. -/
theorem affFiberSum_def {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) (u : ℤ → U) (k : ℕ) :
    affFiberSum a d g x u k = ∑ j ∈ Finset.range k, d ^ (k - 1 - j) * drift a g (u j) x := by rfl

/-- At $k = 0$, `affFiberSum` is `0`. -/
@[simp] theorem affFiberSum_zero {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) (u : ℤ → U) :
    affFiberSum a d g x u 0 = 0 := by rfl

/-- One-step recurrence for `affFiberSum`. -/
theorem affFiberSum_succ {U : Type*} (a d : ℝ) (g : U → ℝ) (x : ℝ) (u : ℤ → U) (k : ℕ) :
    affFiberSum a d g x u (k + 1) = d * affFiberSum a d g x u k + drift a g (u k) x := by
  simp only [affFiberSum_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']; ring

/-- Explicit rollout formula for the fiber-preserving linear system on `AffTwoPos`:
$\varphi(k, (x, y), u) = (x, S_k^u(x, y))$. -/
theorem affFiberRollout_eq {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ)
    (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    Dynamics.stateRollout (fun _ p v ↦ affFiberStep a d hd g v p) ⟨x, y⟩
      (fun n ↦ u n) k = ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ := by
  induction k with
  | zero =>
    simp [Dynamics.stateRollout_zero]
  | succ k ih =>
    rw [Dynamics.stateRollout_succ, ih, affFiberStep_apply]
    refine affTwoPos_ext rfl ?_
    rw [affFiberSum_succ, drift_def]
    ring

/-- Closed-form geometric sum for `affFiberSum` under a constant control $u \equiv u_0$ when
$d \neq 1$. -/
theorem affFiberSum_const {U : Type*} (a d : ℝ) (hd1 : d ≠ 1) (g : U → ℝ)
    (x : ℝ) (u₀ : U) (k : ℕ) :
    affFiberSum a d g x (fun _ ↦ u₀) k = ((1 - d ^ k) / (1 - d)) * drift a g u₀ x := by
  have h1d : 1 - d ≠ 0 := sub_ne_zero.mpr hd1.symm
  suffices h : (1 - d) * affFiberSum a d g x (fun _ ↦ u₀) k = (1 - d ^ k) * drift a g u₀ x by
    calc
      affFiberSum a d g x (fun _ ↦ u₀) k
          = ((1 - d) * affFiberSum a d g x (fun _ ↦ u₀) k) / (1 - d) := by
              rw [mul_div_cancel_left₀ _ h1d]
      _ = ((1 - d ^ k) * drift a g u₀ x) / (1 - d) := by rw [h]
      _ = ((1 - d ^ k) / (1 - d)) * drift a g u₀ x := by ring
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [affFiberSum_succ]
    calc
      (1 - d) * (d * affFiberSum a d g x (fun _ ↦ u₀) k + drift a g u₀ x)
          = d * ((1 - d) * affFiberSum a d g x (fun _ ↦ u₀) k) + (1 - d) * drift a g u₀ x := by
              ring
      _ = d * ((1 - d ^ k) * drift a g u₀ x) + (1 - d) * drift a g u₀ x := by rw [ih]
      _ = (1 - d ^ (k + 1)) * drift a g u₀ x := by rw [pow_succ']; ring

/-- Closed-form sum for `affFiberSum` under a constant control $u \equiv u_0$ when $d = 1$. -/
theorem affFiberSum_const_one {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ) (u₀ : U) (k : ℕ) :
    affFiberSum a 1 g x (fun _ ↦ u₀) k = k * drift a g u₀ x := by
  simp [affFiberSum_def]

/-- Every vertical fiber $\{x\} \times \mathbb{R}$ in `AffTwoPos` has empty interior. -/
theorem interior_fiber_eq_empty (x : PosReal) :
    interior {p : AffTwoPos | p.1 = x} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hp_mem : p.1 = x := interior_subset hp
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨r, hr_pos, hr_sub⟩ := hp
  let q : AffTwoPos := ⟨⟨x.1 + r / 2, by linarith [x.2]⟩, p.2⟩
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball]
    have hdist : dist q p ≤ |q.1.1 - p.1.1| + |q.2 - p.2| := dist_le_abs_add_abs q p
    have hfst : q.1.1 - p.1.1 = r / 2 := by
      simp [q, hp_mem]
    have hsnd : q.2 - p.2 = 0 := sub_self p.2
    rw [hfst, hsnd, abs_of_pos (half_pos hr_pos), abs_zero, add_zero] at hdist
    linarith
  have hq_eq : q.1 = x := hr_sub hq_ball
  have hval : x.1 + r / 2 = x.1 := congrArg Subtype.val hq_eq
  linarith

/-! ### 5. Compact-connected control range and extremal drift functions -/

section ExtremalDrift

/-- Minimum drift $m(x) = \inf_{u \in U} ((a + g(u)) x - a)$. -/
noncomputable def minDrift {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (fun u ↦ drift a g u x))

/-- Maximum drift $M(x) = \sup_{u \in U} ((a + g(u)) x - a)$. -/
noncomputable def maxDrift {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ) : ℝ :=
  sSup (Set.range (fun u ↦ drift a g u x))

/-- Definitional unfolding of `minDrift`. -/
theorem minDrift_def {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ) :
    minDrift a g x = sInf (Set.range (fun u ↦ drift a g u x)) := by rfl

/-- Definitional unfolding of `maxDrift`. -/
theorem maxDrift_def {U : Type*} (a : ℝ) (g : U → ℝ) (x : ℝ) :
    maxDrift a g x = sSup (Set.range (fun u ↦ drift a g u x)) := by rfl

variable {U : Type*} [TopologicalSpace U]

/-- Continuity of `u ↦ drift a g u x` for fixed `a, x : ℝ` when `g` is continuous. -/
theorem continuous_drift (a : ℝ) {g : U → ℝ} (hg : Continuous g) (x : ℝ) :
    Continuous (fun u ↦ drift a g u x) :=
  ((continuous_const.add hg).mul continuous_const).sub continuous_const

/-- Lower bound `minDrift a g x ≤ drift a g u x` for all $u \in U$. -/
theorem minDrift_le_drift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) (x : ℝ) (u : U) :
    minDrift a g x ≤ drift a g u x := by
  have hcomp : IsCompact (Set.range (fun u ↦ drift a g u x)) := by
    rw [← Set.image_univ]
    exact hUcomp.image (continuous_drift a hg x)
  rw [minDrift_def]
  exact csInf_le hcomp.bddBelow (Set.mem_range_self u)

/-- Upper bound `drift a g u x ≤ maxDrift a g x` for all $u \in U$. -/
theorem drift_le_maxDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) (x : ℝ) (u : U) :
    drift a g u x ≤ maxDrift a g x := by
  have hcomp : IsCompact (Set.range (fun u ↦ drift a g u x)) := by
    rw [← Set.image_univ]
    exact hUcomp.image (continuous_drift a hg x)
  rw [maxDrift_def]
  exact le_csSup hcomp.bddAbove (Set.mem_range_self u)

variable [Nonempty U]

/-- Achievement of `minDrift a g x` at some control $u_m \in U$ when $U$ is compact and $g$ is
continuous. -/
theorem exists_minDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) (x : ℝ) :
    ∃ u_m : U, drift a g u_m x = minDrift a g x := by
  have hcomp : IsCompact (Set.range (fun u ↦ drift a g u x)) := by
    rw [← Set.image_univ]
    exact hUcomp.image (continuous_drift a hg x)
  rw [minDrift_def]
  exact hcomp.sInf_mem (Set.range_nonempty _)

/-- Achievement of `maxDrift a g x` at some control $u_M \in U$ when $U$ is compact and $g$ is
continuous. -/
theorem exists_maxDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) (x : ℝ) :
    ∃ u_M : U, drift a g u_M x = maxDrift a g x := by
  have hcomp : IsCompact (Set.range (fun u ↦ drift a g u x)) := by
    rw [← Set.image_univ]
    exact hUcomp.image (continuous_drift a hg x)
  rw [maxDrift_def]
  exact hcomp.sSup_mem (Set.range_nonempty _)

/-- Ordering `minDrift a g x ≤ maxDrift a g x` between minimum and maximum drift. -/
theorem minDrift_le_maxDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) (x : ℝ) :
    minDrift a g x ≤ maxDrift a g x := by
  obtain ⟨u⟩ := ‹Nonempty U›
  exact (minDrift_le_drift hUcomp a hg x u).trans (drift_le_maxDrift hUcomp a hg x u)

/-- Intermediate value characterization: the image of `U` under `u ↦ drift a g u x` is the closed
interval $[m(x), M(x)]$ when $U$ is compact and connected and $g$ is continuous. -/
theorem range_drift_eq_Icc (hUcomp : IsCompact (Set.univ : Set U))
    (hUconn : IsConnected (Set.univ : Set U)) (a : ℝ) {g : U → ℝ} (hg : Continuous g) (x : ℝ) :
    Set.range (fun u ↦ drift a g u x) = Set.Icc (minDrift a g x) (maxDrift a g x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨minDrift_le_drift hUcomp a hg x u, drift_le_maxDrift hUcomp a hg x u⟩
  · have hconn : IsConnected (Set.range (fun u ↦ drift a g u x)) := by
      rw [← Set.image_univ]
      exact hUconn.image (fun u ↦ drift a g u x) (continuous_drift a hg x).continuousOn
    obtain ⟨u_m, hum⟩ := exists_minDrift hUcomp a hg x
    obtain ⟨u_M, huM⟩ := exists_maxDrift hUcomp a hg x
    have hmem_m : minDrift a g x ∈ Set.range (fun u ↦ drift a g u x) := ⟨u_m, hum⟩
    have hmem_M : maxDrift a g x ∈ Set.range (fun u ↦ drift a g u x) := ⟨u_M, huM⟩
    exact hconn.isPreconnected.ordConnected.out hmem_m hmem_M

/-- For $x > 0$, if $u_m$ minimizes $g$, then $m(x) = (a + g(u_m)) x - a$. -/
theorem minDrift_eq_of_pos (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) {x : ℝ} (hx : 0 < x) {u_m : U} (hum : g u_m = sInf (Set.range g)) :
    minDrift a g x = (a + g u_m) * x - a := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  apply le_antisymm
  · exact minDrift_le_drift hUcomp a hg x u_m
  · obtain ⟨u₀, hu₀⟩ := exists_minDrift hUcomp a hg x
    rw [← hu₀, drift_def]
    have hgle : g u_m ≤ g u₀ := by
      rw [hum]
      exact csInf_le hcomp_g.bddBelow (Set.mem_range_self u₀)
    nlinarith

/-- For $x > 0$, if $u_M$ maximizes $g$, then $M(x) = (a + g(u_M)) x - a$. -/
theorem maxDrift_eq_of_pos (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) {x : ℝ} (hx : 0 < x) {u_M : U} (huM : g u_M = sSup (Set.range g)) :
    maxDrift a g x = (a + g u_M) * x - a := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  apply le_antisymm
  · obtain ⟨u₀, hu₀⟩ := exists_maxDrift hUcomp a hg x
    rw [← hu₀, drift_def]
    have hgle : g u₀ ≤ g u_M := by
      rw [huM]
      exact le_csSup hcomp_g.bddAbove (Set.mem_range_self u₀)
    nlinarith
  · exact drift_le_maxDrift hUcomp a hg x u_M

/-- Continuity of `minDrift a g : ℝ → ℝ` when $U$ is compact and $g$ is continuous. -/
theorem continuous_minDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) :
    Continuous (minDrift a g) := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  obtain ⟨u_m, hum⟩ := hcomp_g.sInf_mem (Set.range_nonempty g)
  obtain ⟨u_M, huM⟩ := hcomp_g.sSup_mem (Set.range_nonempty g)
  have heq : minDrift a g = fun x ↦ if 0 ≤ x then (a + g u_m) * x - a else (a + g u_M) * x - a := by
    funext x
    split_ifs with hx
    · apply le_antisymm (minDrift_le_drift hUcomp a hg x u_m)
      obtain ⟨u₀, hu₀⟩ := exists_minDrift hUcomp a hg x
      rw [← hu₀, drift_def, drift_def]
      have hgle : g u_m ≤ g u₀ := hum ▸ csInf_le hcomp_g.bddBelow (Set.mem_range_self u₀)
      nlinarith
    · push Not at hx
      apply le_antisymm (minDrift_le_drift hUcomp a hg x u_M)
      obtain ⟨u₀, hu₀⟩ := exists_minDrift hUcomp a hg x
      rw [← hu₀, drift_def, drift_def]
      have hgle : g u₀ ≤ g u_M := huM ▸ le_csSup hcomp_g.bddAbove (Set.mem_range_self u₀)
      nlinarith
  rw [heq]
  refine Continuous.if (fun x hx ↦ ?_)
    ((continuous_const.mul continuous_id).sub continuous_const)
    ((continuous_const.mul continuous_id).sub continuous_const)
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx
  subst hx
  ring

/-- Continuity of `maxDrift a g : ℝ → ℝ` when $U$ is compact and $g$ is continuous. -/
theorem continuous_maxDrift (hUcomp : IsCompact (Set.univ : Set U)) (a : ℝ) {g : U → ℝ}
    (hg : Continuous g) :
    Continuous (maxDrift a g) := by
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  obtain ⟨u_m, hum⟩ := hcomp_g.sInf_mem (Set.range_nonempty g)
  obtain ⟨u_M, huM⟩ := hcomp_g.sSup_mem (Set.range_nonempty g)
  have heq : maxDrift a g = fun x ↦ if 0 ≤ x then (a + g u_M) * x - a else (a + g u_m) * x - a := by
    funext x
    split_ifs with hx
    · apply le_antisymm _ (drift_le_maxDrift hUcomp a hg x u_M)
      obtain ⟨u₀, hu₀⟩ := exists_maxDrift hUcomp a hg x
      rw [← hu₀, drift_def, drift_def]
      have hgle : g u₀ ≤ g u_M := huM ▸ le_csSup hcomp_g.bddAbove (Set.mem_range_self u₀)
      nlinarith
    · push Not at hx
      apply le_antisymm _ (drift_le_maxDrift hUcomp a hg x u_m)
      obtain ⟨u₀, hu₀⟩ := exists_maxDrift hUcomp a hg x
      rw [← hu₀, drift_def, drift_def]
      have hgle : g u_m ≤ g u₀ := hum ▸ csInf_le hcomp_g.bddBelow (Set.mem_range_self u₀)
      nlinarith
  rw [heq]
  refine Continuous.if (fun x hx ↦ ?_)
    ((continuous_const.mul continuous_id).sub continuous_const)
    ((continuous_const.mul continuous_id).sub continuous_const)
  change x ∈ frontier (Set.Ici (0 : ℝ)) at hx
  rw [frontier_Ici, Set.mem_singleton_iff] at hx
  subst hx
  ring

end ExtremalDrift

/-! ### 6. Bridges to Section 2 (`GeneralControlSystems`) and accessibility -/

section ControlSetBridges

/-- When $h(0) = 1$ and $g(0) = 0$, `affStep a d hd h g` is a linear control system on
`AffTwoPos` (Definition 4). -/
theorem isGroupLinearControlSystem_affStep {U : Type*} [Zero U] (a d : ℝ) (hd : d ≠ 0)
    (h : U → PosReal) (g : U → ℝ) (hh0 : h 0 = 1) (hg0 : g 0 = 0) :
    IsGroupLinearControlSystem (affStep a d hd h g) :=
  ⟨affEndo a d hd, fun p ↦ affStep_zero_eq_affEndo a d hd h g hh0 hg0 p,
    fun u p ↦ affStep_eq_mul_affEndo a d hd h g u p⟩

/-- Proposition 5 instantiated on `affStep`:
$\varphi(k, p, u) = \varphi(k, 1, u) \cdot f_0^k(p)$ for all $p \in \mathrm{Aff}(2,\mathbb{R})_+$,
$u \in \mathcal{U}$, and $k \in \mathbb{Z}$. -/
theorem prop52_biTrajectory_affStep {U : Type*} [Zero U] (a d : ℝ) (hd : d ≠ 0)
    (h : U → PosReal) (g : U → ℝ) (hh0 : h 0 = 1) (hg0 : g 0 = 0)
    (p : AffTwoPos) (u : ℤ → U) (k : ℤ) :
    biTrajectory (affStep a d hd h g) p u k =
      biTrajectory (affStep a d hd h g) 1 u k * (affEndo a d hd ^ k) p := by
  have hlin := isGroupLinearControlSystem_affStep a d hd h g hh0 hg0
  have haut : hlin.aut = affEndo a d hd :=
    MulEquiv.ext fun q ↦ affStep_zero_eq_affEndo a d hd h g hh0 hg0 q
  rw [← haut]
  exact prop52_biTrajectory_linear hlin p u k

/-- Non-negative time evaluation of `biTrajectory` for `affFiberStep a d hd g`. -/
theorem biTrajectory_affFiberStep_natCast {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ)
    (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ := by
  change Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k = _
  rw [Dynamics.biTrajectory_natCast_eq_stateRollout, affFiberRollout_eq]

/-- Every positive-time reachable state from `(x, y)` under `affFiberStep` lies in `{x} × ℝ`. -/
theorem reachableSet_affFiberStep_subset_fiber {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ)
    (x : PosReal) (y : ℝ) :
    reachableSet (affFiberStep a d hd g) ⟨x, y⟩ ⊆ {p : AffTwoPos | p.1 = x} := by
  intro p hp
  rw [Dynamics.mem_reachableSet_iff] at hp
  obtain ⟨k, _, u, rfl⟩ := hp
  have heq : Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ :=
    biTrajectory_affFiberStep_natCast a d hd g x y u k
  rw [heq]; rfl

/-- Every reachable set of `affFiberStep a d hd g` has empty interior in `AffTwoPos`. -/
theorem interior_reachableSet_affFiberStep_eq_empty {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ)
    (p : AffTwoPos) :
    interior (reachableSet (affFiberStep a d hd g) p) = ∅ := by
  apply Set.eq_empty_of_subset_empty
  calc interior (reachableSet (affFiberStep a d hd g) p)
      ⊆ interior {q : AffTwoPos | q.1 = p.1} :=
        interior_mono (reachableSet_affFiberStep_subset_fiber a d hd g p.1 p.2)
    _ = ∅ := interior_fiber_eq_empty p.1

/-- When $h \equiv 1$, the affine system `affFiberStep a d hd g` is not forward accessible. -/
theorem not_isForwardAccessible_affFiberStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) :
    ¬ IsForwardAccessible (affFiberStep a d hd g) := by
  intro hacc
  have hne := hacc (1 : AffTwoPos)
  rw [interior_reachableSet_affFiberStep_eq_empty] at hne
  exact hne.ne_empty rfl

/-- When $h \equiv 1$, the affine system `affFiberStep a d hd g` is not accessible. -/
theorem not_isAccessible_affFiberStep {U : Type*} (a d : ℝ) (hd : d ≠ 0) (g : U → ℝ) :
    ¬ IsAccessible (affFiberStep a d hd g) :=
  fun hacc ↦ not_isForwardAccessible_affFiberStep a d hd g hacc.1

end ControlSetBridges

end Papers.arxiv_2304_08705
