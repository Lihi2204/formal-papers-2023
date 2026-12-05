module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.AffinityInvariance
public import Papers.arxiv_2308_15201.RangeShiftExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Counterexamples to Literal Formulas and Unstated Hypotheses

Genuine-carrier counterexamples demonstrating the mathematical necessity of the repairs
incorporated into the formalization of L. L. Stachó (`arXiv:2308.15201v1`) under standard Lean
axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- Fixed-vertex interpolant and quartic correction: `eq11LiteralF0`, `eq11LiteralQuarticH`,
  `eq11LiteralF0_not_vertex_interp`, `eq11LiteralQuarticH_not_isRsdMod`.
- Closed-domain $C^1$ extension: `cuspSlitDomain`, `cuspSlitFun`, `isClosed_cuspSlitDomain`,
  `cuspSlitDomain_subset_closure_interior`, `isC1On_cuspSlitFun`,
  `not_exists_contDiff_extension_cuspSlitFun`.
- Normal-derivative and shape-regularity hypotheses: `prop314CounterH0`, `prop314CounterH1`,
  `prop314_counterexample`, `tentShape`, `isAdmissibleShapePair_tentShape_ThetaShape`,
  `not_exists_isC1On_edge_ext_tentShape`, `not_exists_prod_isRsdRule_tentShape`,
  `cubicRightShape`, `isAdmissibleShapePair_PhiShape_cubicRightShape`,
  `not_exists_prod_isRsdRule_cubicRightShape`.
- Symmetrization, range-shift, and factor identities: `cor412_literal_eq414_counterexample`,
  `thm415_literal_proof_formula_counterexample`, `cor513_literal_eq514_ex515_false`,
  `cor513_literal_eq514_inconsistent`.

## Source correspondence & errata

- `main.tex` (`arXiv:2308.15201v1`):
  - Section `1`, `223–229` (`(1.1)`): `eq11LiteralF0_not_vertex_interp` (fixed `x - p₁` vs
    `x - pᵢ`) and `eq11LiteralQuarticH_not_isRsdMod` (`30 λ₁² λ₂² λ₃⁴` vs `λ₁² λ₂² λ₃²`).
  - Section `2`, `423–427`: `cuspSlitDomain` / `cuspSlitFun` (closed domain with dense interior
    and intrinsic `C¹` function admitting no `C¹(ℝ²)` extension).
  - Section `3`, `1218–1227` (Proposition `3.14`): `prop314_counterexample` (missing normal
    derivative hypothesis along `∂ℝ₊²`).
  - Section `3`, `1265–1276` (Remark `3.16`): `tentShape` (`C¹ \ C²` shape without `C¹(ℝ₊²)`
    derivative extension) and `cubicRightShape` (`Ψ₁'(1) ≠ 0` obstruction).
  - Section `4`, `1711–1714` (`(4.14)`) and `1843–1898` (`(4.16)`):
    `cor412_literal_eq414_counterexample` and `thm415_literal_proof_formula_counterexample`.
  - Section `5`, `2443–2450` (`(5.14)`): `cor513_literal_eq514_ex515_false` and
    `cor513_literal_eq514_inconsistent` (duplicated `χ₀(t₂, t₃, t₁)` vs `χ₀(t₃, t₁, t₂)`).
-/

public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

private lemma contDiff_coord2 (k : Fin 2) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) k).contDiff

private lemma contDiff_coord3 (k : Fin 3) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).contDiff

private lemma vec2_mem_orthant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    vec2 a b ∈ nonnegOrthant 2 :=
  fun q ↦ by fin_cases q <;> simp [ha, hb]

private lemma vec3_mem_simplex {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) : vec3 a b c ∈ unitSimplex3 :=
  ⟨fun q ↦ by fin_cases q <;> simp [ha, hb, hc], hs⟩

private lemma line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p v : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p v : E) :
    HasDerivAt (fun s : ℝ ↦ f (p + s • v)) (fderiv ℝ f p v) 0 := by
  have hf_at : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using (hf.differentiable one_ne_zero p).hasFDerivAt
  simpa [Function.comp_def] using hf_at.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt p v 0)

private lemma c1FDeriv_apply_of_line {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hdense : Ω ⊆ closure (interior Ω)) {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiff ℝ 1 f)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ Ω) (v : EuclideanSpace ℝ (Fin N)) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (y + s • v)) d 0) : c1FDeriv Ω f y v = d :=
  (c1FDeriv_eq_fderiv_of_contDiff hdense hf hy).symm ▸ (hasDerivAt_comp_line hf y v).unique hd

private lemma tendsto_add_smul_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₀ v : E) : Tendsto (fun s : ℝ ↦ p₀ + s • v) (𝓝[>] 0) (𝓝 p₀) := by
  have hc : Continuous (fun s : ℝ ↦ p₀ + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma vec2_edge_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ vec2 s (1 - s)) (vec2 1 (-1)) t := by
  rw [show (fun s : ℝ ↦ vec2 s (1 - s)) = fun s ↦ vec2 0 1 + s • vec2 1 (-1) from
    funext fun s ↦ vec2_ext (by simp) (by simp; ring)]
  exact line_hasDerivAt (vec2 0 1) (vec2 1 (-1)) t

private lemma derivWeight_std (i : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    derivWeight stdPlanarTriangle i v = ![-(v 0 + v 1), v 0, v 1] i := by
  rw [derivWeight_eq_diff stdPlanarTriangle i 0 v]
  fin_cases i
  · simp; ring
  · simp
  · simp

private lemma extPartialDeriv_prod_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω)
    (hC1 : IsC1On Ω (fun x ↦ h (vec2 (x 0) (x 1)) * x 2))
    (hh : IsC0OneOn (nonnegOrthant 2) h) (m : Fin 3) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ unitSimplex3) :
    extPartialDeriv Ω (fun x ↦ h (vec2 (x 0) (x 1)) * x 2) m p =
      extPartialDeriv (nonnegOrthant 3) (fun x ↦ h (vec2 (x 0) (x 1)) * x 2) m p :=
  extPartialDeriv_unitSimplex3_eq hsub hint hC1 unitSimplex3_subset_nonnegOrthant
    unitSimplex3Interior_subset_interior_nonnegOrthant (isC0OneOn_prod_t2 hh).2.1 m hp

private lemma eq_zero_of_Ioo {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    exact tendsto_nhds_unique ((hf 0 ht).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (h0 y hy).symm))
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hne : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
      exact tendsto_nhds_unique
        ((hf 1 ht).tendsto.mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (h0 y hy).symm))
    · exact h0 t ⟨ht0, ht1⟩

/-! ### 1. Fixed-Vertex Interpolant and Quartic Correction Counterexamples -/

/-- Basic triangular Hermite combination evaluated with a fixed reference vertex $\mathbf{p}_0$
in every gradient term instead of $\mathbf{x} - \mathbf{p}_i$. -/
@[expose] noncomputable def eq11LiteralF0 (g : FirstOrderGerm) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 3, (PhiShape (baryWeight g.tri i x) * g.val i +
    ThetaShape (baryWeight g.tri i x) * g.grad i (x - g.tri.points 0))

/-- Definitional unfolding of `eq11LiteralF0`. -/
theorem eq11LiteralF0_def (g : FirstOrderGerm) :
    eq11LiteralF0 g = fun x ↦ ∑ i : Fin 3, (PhiShape (baryWeight g.tri i x) * g.val i +
      ThetaShape (baryWeight g.tri i x) * g.grad i (x - g.tri.points 0)) := rfl

/-- Pointwise evaluation of `eq11LiteralF0`. -/
@[simp] theorem eq11LiteralF0_apply (g : FirstOrderGerm) (x : EuclideanSpace ℝ (Fin 2)) :
    eq11LiteralF0 g x = ∑ i : Fin 3, (PhiShape (baryWeight g.tri i x) * g.val i +
      ThetaShape (baryWeight g.tri i x) * g.grad i (x - g.tri.points 0)) := rfl

/-- Using a fixed reference vertex $\mathbf{p}_0$ in all three gradient terms breaks vertex
value interpolation at $\mathbf{p}_1$ on `stdPlanarTriangle`. -/
theorem eq11LiteralF0_not_vertex_interp :
    let g := FirstOrderGerm.affineGerm stdPlanarTriangle (baryWeight stdPlanarTriangle 1)
    eq11LiteralF0 g (stdPlanarTriangle.points 1) ≠ g.val 1 := by
  dsimp only; rw [eq11LiteralF0_apply, Fin.sum_univ_three]
  simp only [FirstOrderGerm.affineGerm_tri, FirstOrderGerm.affineGerm_val,
    FirstOrderGerm.affineGerm_grad, baryWeight_vertex, ite_true,
    show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
    PhiShape_zero, PhiShape_one, ThetaShape_zero, ThetaShape_one]
  change (0 * 0 + 0 * (baryWeight stdPlanarTriangle 1).linear _) +
    (1 * 1 + 1 * (baryWeight stdPlanarTriangle 1).linear
      (stdPlanarTriangle.points 1 - stdPlanarTriangle.points 0)) +
    (0 * 0 + 0 * (baryWeight stdPlanarTriangle 1).linear _) ≠ 1
  rw [← derivWeight_apply, derivWeight_sub_vertex]; simp

/-- Polynomial correction term obtained when $\lambda_2^2$ is squared twice in the symmetric
quadratic-monomial correction formula. -/
@[expose] noncomputable def eq11LiteralQuarticH (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let r (i j k : Fin 3) : ℝ :=
    (derivWeight g.tri i (u k) * (30 * g.val i + 12 * g.grad i (g.tri.points j - g.tri.points i)) +
     derivWeight g.tri j (u k) * (30 * g.val j + 12 * g.grad j (g.tri.points i - g.tri.points j))) /
    derivWeight g.tri k (u k)
  30 * (baryWeight g.tri 0 x * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 4) * r 1 2 0 +
  30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x * baryWeight g.tri 2 x ^ 4) * r 0 2 1 +
  30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 3) * r 0 1 2

/-- Definitional unfolding of `eq11LiteralQuarticH`. -/
theorem eq11LiteralQuarticH_def (g : FirstOrderGerm) (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    eq11LiteralQuarticH g u = fun x ↦
      let r (i j k : Fin 3) : ℝ :=
        (derivWeight g.tri i (u k) *
            (30 * g.val i + 12 * g.grad i (g.tri.points j - g.tri.points i)) +
          derivWeight g.tri j (u k) *
            (30 * g.val j + 12 * g.grad j (g.tri.points i - g.tri.points j))) /
        derivWeight g.tri k (u k)
      30 * (baryWeight g.tri 0 x * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 4) * r 1 2 0 +
      30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x * baryWeight g.tri 2 x ^ 4) * r 0 2 1 +
      30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 3) *
        r 0 1 2 := rfl

/-- Pointwise evaluation of `eq11LiteralQuarticH`. -/
@[simp] theorem eq11LiteralQuarticH_apply (g : FirstOrderGerm)
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    eq11LiteralQuarticH g u x =
      let r (i j k : Fin 3) : ℝ :=
        (derivWeight g.tri i (u k) *
            (30 * g.val i + 12 * g.grad i (g.tri.points j - g.tri.points i)) +
          derivWeight g.tri j (u k) *
            (30 * g.val j + 12 * g.grad j (g.tri.points i - g.tri.points j))) /
        derivWeight g.tri k (u k)
      30 * (baryWeight g.tri 0 x * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 4) * r 1 2 0 +
      30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x * baryWeight g.tri 2 x ^ 4) * r 0 2 1 +
      30 * (baryWeight g.tri 0 x ^ 2 * baryWeight g.tri 1 x ^ 2 * baryWeight g.tri 2 x ^ 3) *
        r 0 1 2 := rfl

/-- Squaring $\lambda_2^2$ twice causes `eq11LiteralQuarticH` to vanish to order $\ge 3$ along
the edge $[p_0, p_1]$, violating the RSD modifier condition at the edge midpoint. -/
theorem eq11LiteralQuarticH_not_isRsdMod :
    let g : FirstOrderGerm := ⟨stdPlanarTriangle, ![1, 0, 0], fun _ ↦ 0⟩
    ¬ IsRsdMod PhiShape ThetaShape g stdEdgeDirs (eq11LiteralQuarticH g stdEdgeDirs) := by
  dsimp only; set g : FirstOrderGerm := ⟨stdPlanarTriangle, ![1, 0, 0], fun _ ↦ 0⟩; intro hmod
  have hhedge := (isRsdMod_iff_edgePoint isAdmissibleShapePair_phi_theta g stdEdgeDirs hmod.1).mp
    hmod 0 1 2 (by decide) (1 / 2) ⟨by norm_num, by norm_num⟩
  let q : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (-900 : ℝ) * (1 - x 0 - x 1) ^ 2 * x 0 * (x 0 + x 1)
  have h0 := contDiff_coord2 0; have h1 := contDiff_coord2 1
  have hq_sm : ContDiff ℝ 1 q :=
    ((contDiff_const.mul (((contDiff_const.sub h0).sub h1).pow 2)).mul h0).mul (h0.add h1)
  have hp_eq : ∀ x, eq11LiteralQuarticH g stdEdgeDirs x = x 1 ^ 3 * q x := fun x ↦ by
    simp only [eq11LiteralQuarticH_apply, q, g, derivWeight_std, stdEdgeDirs_def,
      baryWeight_stdPlanarTriangle_zero, baryWeight_stdPlanarTriangle_one,
      baryWeight_stdPlanarTriangle_two]; norm_num; ring
  let y := edgePoint stdPlanarTriangle 0 1 (1 / 2)
  have hy_coord : y = vec2 (1 / 2) 0 :=
    vec2_ext (by simp [y, edgePoint_def]; norm_num) (by simp [y, edgePoint_def])
  have hlhs : c1FDeriv g.tri.closedSimplex (eq11LiteralQuarticH g stdEdgeDirs) y
      (stdEdgeDirs 2) = 0 := by
    refine c1FDeriv_apply_of_line (closedSimplex_subset_closure_interior g.tri)
      (funext hp_eq ▸ (h1.pow 3).mul hq_sm)
      (edgePoint_mem_closedSimplex g.tri 0 1 ⟨by norm_num, by norm_num⟩) (stdEdgeDirs 2) ?_
    rw [show (fun s : ℝ ↦ eq11LiteralQuarticH g stdEdgeDirs (y + s • stdEdgeDirs 2)) =
        fun s ↦ (-s) ^ 3 * q (y + s • stdEdgeDirs 2) from funext fun s ↦ by
      rw [hp_eq, hy_coord]; simp [stdEdgeDirs_def]]
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.pow 3).fun_mul
      (hasDerivAt_comp_line hq_sm y (stdEdgeDirs 2))
  rw [hlhs, extDerivReal_PhiShape ⟨by norm_num, by norm_num⟩] at hhedge
  simp only [g, derivWeight_std, stdEdgeDirs_def] at hhedge; norm_num at hhedge

/-! ### 2. Closed-Domain $C^1$ Extension Discrepancy -/

/-- Closed planar cusp-slit domain $\{x \in \mathbb{R}^2 \mid x_0 \le 0 \text{ or }
x_0^3 \le |x_1|\}$. -/
@[expose] def cuspSlitDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0 ∨ x 0 ^ 3 ≤ |x 1|}

/-- Definitional unfolding of `cuspSlitDomain`. -/
theorem cuspSlitDomain_def :
    cuspSlitDomain = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∨ x 0 ^ 3 ≤ |x 1|} := rfl

/-- Membership equivalence for `cuspSlitDomain`. -/
@[simp] theorem mem_cuspSlitDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cuspSlitDomain ↔ x 0 ≤ 0 ∨ x 0 ^ 3 ≤ |x 1| := Iff.rfl

/-- Piecewise quadratic function on `cuspSlitDomain` taking opposite signs across the slit
$\{x_0 > 0,\, x_1 = 0\}$. -/
@[expose] noncomputable def cuspSlitFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 ≤ 0 then 0 else if 0 ≤ x 1 then x 0 ^ 2 else -(x 0 ^ 2)

/-- Definitional unfolding of `cuspSlitFun`. -/
theorem cuspSlitFun_def : cuspSlitFun = fun x : EuclideanSpace ℝ (Fin 2) ↦
    if x 0 ≤ 0 then 0 else if 0 ≤ x 1 then x 0 ^ 2 else -(x 0 ^ 2) := rfl

/-- Pointwise evaluation of `cuspSlitFun`. -/
@[simp] theorem cuspSlitFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cuspSlitFun x = if x 0 ≤ 0 then 0 else if 0 ≤ x 1 then x 0 ^ 2 else -(x 0 ^ 2) := rfl

/-- `cuspSlitDomain` is closed in $\mathbb{R}^2$. -/
theorem isClosed_cuspSlitDomain : IsClosed cuspSlitDomain :=
  (isClosed_le (contDiff_coord2 0).continuous continuous_const).union
    (isClosed_le ((contDiff_coord2 0).continuous.pow 3) (contDiff_coord2 1).continuous.abs)

/-- `cuspSlitDomain` has dense interior in $\mathbb{R}^2$. -/
theorem cuspSlitDomain_subset_closure_interior :
    cuspSlitDomain ⊆ closure (interior cuspSlitDomain) := by
  have hp0 := (contDiff_coord2 0).continuous; have hp1 := (contDiff_coord2 1).continuous
  have hU_sub : {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0} ∪ {x | 0 < x 0 ∧ x 0 ^ 3 < |x 1|} ⊆
      interior cuspSlitDomain := interior_maximal
    (fun _ hx ↦ hx.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.2.le))
    ((isOpen_lt hp0 continuous_const).union
      ((isOpen_lt continuous_const hp0).inter (isOpen_lt (hp0.pow 3) hp1.abs)))
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε; have hδ : 0 < ε / 2 := half_pos hε
  have hdist : ∀ a b : ℝ, |a| + |b| < ε →
      dist x (vec2 (x 0 + a) (x 1 + b)) < ε := fun a b hab ↦ by
    rw [dist_comm, dist_eq_norm,
      show vec2 (x 0 + a) (x 1 + b) - x = vec2 a b from vec2_ext (by simp) (by simp),
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [vec2_apply_zero, vec2_apply_one, Real.norm_eq_abs, sq_abs]
    refine (Real.sqrt_le_sqrt ?_).trans_lt ((Real.sqrt_sq (by positivity)).trans_lt hab)
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  by_cases hx0 : x 0 ≤ 0
  · exact ⟨vec2 (x 0 + (-(ε / 2))) (x 1 + 0), hU_sub (Or.inl (by simp; linarith)),
      hdist _ 0 (by rw [abs_zero, add_zero, abs_neg, abs_of_pos hδ]; exact half_lt_self hε)⟩
  · push Not at hx0
    let s : ℝ := if 0 ≤ x 1 then ε / 2 else -(ε / 2)
    have hxcusp : x 0 ^ 3 < |x 1 + s| := by
      have hle : x 0 ^ 3 ≤ |x 1| := hx.resolve_left (not_le.mpr hx0)
      dsimp [s]; split_ifs with hx1
      · rw [abs_of_nonneg (add_nonneg hx1 hδ.le), abs_of_nonneg hx1] at *; linarith
      · push Not at hx1; rw [abs_of_neg hx1] at hle
        rw [abs_of_neg (by linarith : x 1 + -(ε / 2) < 0)]; linarith
    exact ⟨vec2 (x 0 + 0) (x 1 + s), hU_sub (Or.inr ⟨by simp [hx0], by simpa using hxcusp⟩),
      hdist 0 s (by rw [abs_zero, zero_add]; dsimp [s]; split_ifs <;>
        [rw [abs_of_pos hδ]; rw [abs_neg, abs_of_pos hδ]] <;> exact half_lt_self hε)⟩

private noncomputable def halfQuad (s : ℝ) : ℝ := if s ≤ 0 then 0 else s ^ 2
private noncomputable def halfQuadDeriv (s : ℝ) : ℝ := if s ≤ 0 then 0 else 2 * s

private lemma halfQuad_hasDerivAt (s : ℝ) : HasDerivAt halfQuad (halfQuadDeriv s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [halfQuadDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hs.le h]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hr.le h)
  · rw [halfQuadDeriv, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    simp only [zero_add, smul_zero, sub_zero, halfQuad, le_refl, ↓reduceIte, Real.norm_eq_abs]
    split_ifs <;> [ (rw [abs_zero]; positivity);
      (rw [abs_pow, sq]; exact mul_le_mul_of_nonneg_right hr.le (abs_nonneg r)) ]
  · rw [halfQuadDeriv, ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)]
    exact ((hasDerivAt_pow 2 s).congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h))

private lemma continuous_halfQuadDeriv : Continuous halfQuadDeriv := by
  have heq : halfQuadDeriv = fun s : ℝ ↦ max 0 (2 * s) := funext fun s ↦ by
    dsimp [halfQuadDeriv]; split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  exact heq ▸ continuous_const.max (continuous_const.mul continuous_id)

private lemma cuspSlit_cont0 (F : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : ℝ → ℝ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) (hF : ∀ y, |F y| = φ (y 0)) (hφc : Continuous φ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ cuspSlitDomain) (hx1 : x 1 = 0) :
    ContinuousWithinAt F cuspSlitDomain x := by
  have hx0 : x 0 ≤ 0 := hx.elim id fun h1 ↦
    (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp (by simpa [hx1] using h1)
  have hFx : F x = 0 := abs_eq_zero.mp ((hF x).trans (hφ0 _ hx0))
  have ht0 : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ φ (y 0)) (𝓝 x) (𝓝 0) := by
    change Tendsto (φ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) (𝓝 x) (𝓝 0)
    rw [← hφ0 _ hx0]
    exact ((hφc.comp (contDiff_coord2 0).continuous).continuousAt (x := x)).tendsto
  have hlim : Tendsto (fun y ↦ ‖F y‖) (𝓝 x) (𝓝 0) :=
    ht0.congr (fun y ↦ by rw [← hF y, Real.norm_eq_abs])
  have hca : ContinuousAt F x := by
    rw [ContinuousAt, hFx]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  exact hca.continuousWithinAt

/-- `cuspSlitFun` belongs to $C^1(\Omega)$ on `cuspSlitDomain`. -/
theorem isC1On_cuspSlitFun : IsC1On cuspSlitDomain cuspSlitFun := by
  have hp0 := (contDiff_coord2 0).continuous; have hp1 := (contDiff_coord2 1).continuous
  have hhq_cont : Continuous halfQuad :=
    continuous_iff_continuousAt.mpr fun s ↦ (halfQuad_hasDerivAt s).continuousAt
  let sgn : ℝ → ℝ := fun y ↦ if 0 ≤ y then 1 else -1
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦
    if k = 0 then sgn (x 1) * halfQuadDeriv (x 0) else 0
  have hev_nz : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 1 ≠ 0 →
      cuspSlitFun =ᶠ[𝓝 x] (fun y ↦ sgn (x 1) * halfQuad (y 0)) ∧
      g 0 =ᶠ[𝓝 x] (fun y ↦ sgn (x 1) * halfQuadDeriv (y 0)) := fun {x} hx1 ↦ by
    have hm := ((isOpen_const.and (isOpen_lt continuous_const hp1)).union
      (isOpen_const.and (isOpen_lt hp1 continuous_const))).mem_nhds
      (hx1.lt_or_gt.elim (fun h ↦ Or.inr ⟨h, h⟩) (fun h ↦ Or.inl ⟨h, h⟩))
    refine ⟨Filter.eventually_of_mem hm fun y hy ↦ ?_,
        Filter.eventually_of_mem hm fun y hy ↦ ?_⟩ <;>
      rcases hy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [cuspSlitFun_apply, halfQuad, g, sgn, hx.le, hy.le, not_le.mpr hx, not_le.mpr hy]
  have hcont_f : ContinuousOn cuspSlitFun cuspSlitDomain := fun x hx ↦ by
    by_cases hx1 : x 1 = 0
    · exact cuspSlit_cont0 cuspSlitFun halfQuad
        (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (fun y ↦ by dsimp only [halfQuad, cuspSlitFun]; split_ifs <;>
          [exact abs_zero; exact abs_of_nonneg (sq_nonneg _);
            exact (abs_neg _).trans (abs_of_nonneg (sq_nonneg _))])
        hhq_cont hx hx1
    · exact ((continuous_const.mul (hhq_cont.comp hp0)).continuousAt.congr
        (hev_nz hx1).1.symm).continuousWithinAt
  have hcont_g : ∀ k, ContinuousOn (g k) cuspSlitDomain := fun k ↦ by
    fin_cases k
    · change ContinuousOn (g 0) cuspSlitDomain; intro x hx; by_cases hx1 : x 1 = 0
      · exact cuspSlit_cont0 (g 0) halfQuadDeriv
          (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
          (fun y ↦ by dsimp [g]; rw [abs_mul, show |sgn (y 1)| = 1 by
              dsimp [sgn]; split_ifs <;> norm_num, one_mul,
              abs_of_nonneg (by dsimp [halfQuadDeriv]; split_ifs <;> linarith)])
          continuous_halfQuadDeriv hx hx1
      · exact ((continuous_const.mul (continuous_halfQuadDeriv.comp hp0)).continuousAt.congr
          (hev_nz hx1).2.symm).continuousWithinAt
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun y _ ↦ by simp [g]
  refine ⟨cuspSlitDomain_subset_closure_interior, hcont_f, g, hcont_g, fun x hx k ↦ ?_⟩
  have hline_at0 : Tendsto (fun t : ℝ ↦ x + EuclideanSpace.single k t) (𝓝 (0 : ℝ)) (𝓝 x) := by
    rw [show (fun t : ℝ ↦ x + EuclideanSpace.single k t) =
        fun t : ℝ ↦ x + t • EuclideanSpace.single k (1 : ℝ) from
      funext fun t ↦ vec2_ext (by fin_cases k <;> simp) (by fin_cases k <;> simp)]
    have hc : Continuous (fun t : ℝ ↦ x + t • EuclideanSpace.single k (1 : ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hy_mem := interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, show vec2 (x 0 + r / 2) 0 - x = vec2 (r / 2) 0 from
            vec2_ext (by simp) (by simp [hx1]), EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [vec2_apply_zero, vec2_apply_one, Real.norm_eq_abs, abs_zero, zero_pow
          two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos (half_pos hr0)]; linarith))
      simp only [mem_cuspSlitDomain_iff, vec2_apply_zero, vec2_apply_one, abs_zero] at hy_mem
      have : 0 < (x 0 + r / 2) ^ 3 := pow_pos (by linarith) 3
      rcases hy_mem with h1 | h2 <;> linarith
    have hgk : g k x = 0 := by fin_cases k <;> simp [g, halfQuadDeriv, hx0.le]
    have hev0 : cuspSlitFun =ᶠ[𝓝 x] fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt hp0 continuous_const).mem_nhds hx0) fun y hy ↦ by
        rw [cuspSlitFun_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hy.le hn]
    exact hgk ▸ (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hline_at0.eventually hev0)
  · have hline_ev := hline_at0.eventually (hev_nz hx1).1
    fin_cases k
    · change HasDerivAt _ (g 0 x) 0
      have hd := (((add_zero (x 0)).symm ▸ halfQuad_hasDerivAt (x 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))).const_mul (sgn (x 1))
      simp only [Function.comp_def, add_zero, mul_one, g, ↓reduceIte] at hd ⊢
      exact hd.congr_of_eventuallyEq (hline_ev.mono fun t ht ↦ by simpa using ht)
    · change HasDerivAt _ (g 1 x) 0; simp only [g, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact (hasDerivAt_const (0 : ℝ) (sgn (x 1) * halfQuad (x 0))).congr_of_eventuallyEq
        (hline_ev.mono fun t ht ↦ by simpa using ht)

/-- `cuspSlitFun` admits no continuously differentiable extension to $\mathbb{R}^2$. -/
theorem not_exists_contDiff_extension_cuspSlitFun :
    ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 F ∧ EqOn F cuspSlitFun cuspSlitDomain := by
  rintro ⟨F, hF, hEq⟩
  obtain ⟨xM, -, hxM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    (((hF.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := vec2 0 1))).norm).continuousOn
  let M : ℝ := ‖fderiv ℝ F xM (vec2 0 1)‖ + 1; have hM : 0 < M := by positivity
  let r : ℝ := min (1 / 2 : ℝ) (1 / (M + 1))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 r s
  have hmvt := (convex_Icc (-r ^ 3) (r ^ 3)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F ∘ γ) (f' := fun s ↦ fderiv ℝ F (γ s) (vec2 0 1)) (C := M)
    (fun s _ ↦ ((hF.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s
      (by rw [show γ = fun t : ℝ ↦ vec2 r 0 + t • vec2 0 1 from
          funext fun t ↦ vec2_ext (by simp [γ]) (by simp [γ])]
          exact line_hasDerivAt (vec2 r 0) (vec2 0 1) s)).hasDerivWithinAt)
    (fun s hs ↦ by
      have hmem : γ s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [γ, vec2_apply_zero, vec2_apply_one, Real.norm_eq_abs, sq_abs]
        have hs' : |s| ≤ 1 / 8 := (abs_le.mpr ⟨hs.1, hs.2⟩).trans
          (by nlinarith [min_le_left (1 / 2 : ℝ) (1 / (M + 1)), pow_nonneg hr_pos.le 2])
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num))
        nlinarith [min_le_left (1 / 2 : ℝ) (1 / (M + 1)), sq_abs s, abs_nonneg s]
      exact (hxM hmem).trans (le_add_of_nonneg_right zero_le_one))
    ⟨le_rfl, by nlinarith [pow_pos hr_pos 3]⟩ ⟨by nlinarith [pow_pos hr_pos 3], le_rfl⟩
  have hval_pos : F (γ (r ^ 3)) = r ^ 2 := by
    rw [hEq (Or.inr (by simp [γ, abs_of_pos (pow_pos hr_pos 3)]))]
    simp [γ, not_le.mpr hr_pos, (pow_pos hr_pos 3).le]
  have hval_neg : F (γ (-r ^ 3)) = -(r ^ 2) := by
    rw [hEq (Or.inr (by simp [γ, abs_neg, abs_of_pos (pow_pos hr_pos 3)]))]
    simp [γ, not_le.mpr hr_pos, not_le.mpr (neg_lt_zero.mpr (pow_pos hr_pos 3))]
  simp only [Function.comp_def, hval_pos, hval_neg, Real.norm_eq_abs] at hmvt
  have h1 : 2 * r ^ 2 ≤ M * (2 * r ^ 3) := by
    change |r ^ 2 - -(r ^ 2)| ≤ M * |r ^ 3 - -(r ^ 3)| at hmvt
    rwa [show r ^ 2 - -(r ^ 2) = 2 * r ^ 2 by ring, abs_of_pos (by positivity),
      show r ^ 3 - -(r ^ 3) = 2 * r ^ 3 by ring, abs_of_pos (by positivity)] at hmvt
  have h1' : 1 ≤ M * r := le_of_mul_le_mul_left (a := 2 * r ^ 2)
    (by linarith [show M * (2 * r ^ 3) = 2 * r ^ 2 * (M * r) by ring]) (by positivity)
  have h2 : M * r ≤ M / (M + 1) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le).trans_eq (by ring)
  linarith [(div_lt_one (by linarith : (0 : ℝ) < M + 1)).mpr (by linarith : M < M + 1)]

/-! ### 3. Missing Normal-Derivative Hypothesis in Product Construction -/

/-- First planar factor $h_0(t_0, t_1) = 30 t_0^2 t_1^2 + t_0 t_1 (1 - t_0 - t_1)$ vanishing on
$\partial\mathbb{R}_+^2$ and restricting to $\Phi'(t)$ on $t_0 + t_1 = 1$, but with nonzero
normal derivative $D_1 h_0(0, t_1) = t_1 (1 - t_1)$. -/
@[expose] noncomputable def prop314CounterH0 (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  30 * t 0 ^ 2 * t 1 ^ 2 + t 0 * t 1 * (1 - t 0 - t 1)

/-- Definitional unfolding of `prop314CounterH0`. -/
theorem prop314CounterH0_def : prop314CounterH0 = fun t : EuclideanSpace ℝ (Fin 2) ↦
    30 * t 0 ^ 2 * t 1 ^ 2 + t 0 * t 1 * (1 - t 0 - t 1) := rfl

/-- Pointwise evaluation of `prop314CounterH0`. -/
@[simp] theorem prop314CounterH0_apply (t : EuclideanSpace ℝ (Fin 2)) :
    prop314CounterH0 t = 30 * t 0 ^ 2 * t 1 ^ 2 + t 0 * t 1 * (1 - t 0 - t 1) := rfl

/-- Second planar factor $h_1(t_0, t_1) = 12 t_0^2 t_1^2$ matching the quartic shape function
$\Theta$ along $t_0 + t_1 = 1$. -/
@[expose] noncomputable def prop314CounterH1 (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  12 * t 0 ^ 2 * t 1 ^ 2

/-- Definitional unfolding of `prop314CounterH1`. -/
theorem prop314CounterH1_def :
    prop314CounterH1 = fun t : EuclideanSpace ℝ (Fin 2) ↦ 12 * t 0 ^ 2 * t 1 ^ 2 := rfl

/-- Pointwise evaluation of `prop314CounterH1`. -/
@[simp] theorem prop314CounterH1_apply (t : EuclideanSpace ℝ (Fin 2)) :
    prop314CounterH1 t = 12 * t 0 ^ 2 * t 1 ^ 2 := rfl

/-- Without vanishing normal derivatives along the boundary rays of $\mathbb{R}_+^2$, the product
$h_r(t_0, t_1) t_2$ fails to be an RSD rule and fails to generate an RSD modifier. -/
theorem prop314_counterexample :
    IsAdmissibleShapePair PhiShape ThetaShape ∧
    IsC0OneOn (nonnegOrthant 2) prop314CounterH0 ∧
    IsC0OneOn (nonnegOrthant 2) prop314CounterH1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      prop314CounterH0 (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) PhiShape t ∧
      prop314CounterH1 (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) ThetaShape t * (1 - t)) ∧
    ¬ IsRsdRule PhiShape ThetaShape
        (fun x ↦ prop314CounterH0 (vec2 (x 0) (x 1)) * x 2)
        (fun x ↦ prop314CounterH1 (vec2 (x 0) (x 1)) * x 2) ∧
    ¬ IsRsdMod PhiShape ThetaShape ⟨stdPlanarTriangle, ![1, 0, 0], fun _ ↦ 0⟩ stdEdgeDirs
        (rsdCorrection (fun x ↦ prop314CounterH0 (vec2 (x 0) (x 1)) * x 2)
          (fun x ↦ prop314CounterH1 (vec2 (x 0) (x 1)) * x 2)
          ⟨stdPlanarTriangle, ![1, 0, 0], fun _ ↦ 0⟩ stdEdgeDirs) := by
  have h0 := contDiff_coord2 0; have h1 := contDiff_coord2 1
  have hH0_sm : ContDiff ℝ 1 prop314CounterH0 :=
    ((contDiff_const.mul (h0.pow 2)).mul (h1.pow 2)).add
      ((h0.mul h1).mul ((contDiff_const.sub h0).sub h1))
  have hH1_sm : ContDiff ℝ 1 prop314CounterH1 := (contDiff_const.mul (h0.pow 2)).mul (h1.pow 2)
  have mk_c01 : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 1 f →
      (∀ x, x 0 = 0 ∨ x 1 = 0 → f x = 0) → IsC0OneOn (nonnegOrthant 2) f := fun hf hz ↦
    ⟨isClosed_nonnegOrthant 2, IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 2) hf,
      fun x hx ↦ by
        rw [frontier_nonnegOrthant 2] at hx; obtain ⟨_, k, hk⟩ := hx
        exact hz x (by fin_cases k <;> [exact Or.inl hk; exact Or.inr hk])⟩
  have hH0_c01 := mk_c01 hH0_sm fun x hx ↦ by rcases hx with h | h <;> simp [h]
  have hH1_c01 := mk_c01 hH1_sm fun x hx ↦ by rcases hx with h | h <;> simp [h]
  let χ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ prop314CounterH0 (vec2 (x 0) (x 1)) * x 2
  let χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ prop314CounterH1 (vec2 (x 0) (x 1)) * x 2
  refine ⟨isAdmissibleShapePair_phi_theta, hH0_c01, hH1_c01, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [extDerivReal_PhiShape ht, extDerivReal_ThetaShape ht]
    constructor <;>
      (simp only [prop314CounterH0_apply, prop314CounterH1_apply, vec2_apply_zero, vec2_apply_one]
       ring)
  · rintro ⟨Ω, hrule⟩
    let p : EuclideanSpace ℝ (Fin 3) := vec3 0 (1 / 2) (1 / 2)
    have hp_edge : p ∈ unitSimplex3Edge 0 :=
      ⟨vec3_mem_simplex le_rfl (by norm_num) (by norm_num) (by norm_num), rfl⟩
    have hzero := (hrule.extPartialDeriv_edge_zero_one (Or.inl hp_edge) 0).1
    rw [extPartialDeriv_prod_eq hrule.unitSimplex3_subset
        hrule.unitSimplex3Interior_subset_interior hrule.isC1On_left hH0_c01 0 hp_edge.1,
      extPartialDeriv_prod_t2 hH0_c01.2.1 0 (unitSimplex3_subset_nonnegOrthant hp_edge.1)]
      at hzero
    dsimp only at hzero
    rw [← c1FDeriv_single (nonnegOrthant 2) prop314CounterH0 (vec2 (p 0) (p 1)) 0,
      c1FDeriv_apply_of_line (nonnegOrthant_subset_closure_interior 2) hH0_sm
        (vec2_mem_orthant (by simp [p]) (by norm_num [p])) (EuclideanSpace.single 0 1)
        (d := 1 / 4) (by
        rw [show (fun r : ℝ ↦ prop314CounterH0
              (vec2 (p 0) (p 1) + r • EuclideanSpace.single (0 : Fin 2) 1)) =
            fun r ↦ 30 * r ^ 2 * (1 / 2) ^ 2 + r * (1 / 2) * (1 / 2 - r) from funext fun r ↦ by
          have hadd : vec2 (p 0) (p 1) + r • EuclideanSpace.single (0 : Fin 2) 1 =
              vec2 r (1 / 2) :=
            vec2_ext (by simp [p]) (by simp [p])
          rw [hadd, prop314CounterH0_apply, vec2_apply_zero, vec2_apply_one]; ring]
        exact ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 30).mul_const ((1 / 2 : ℝ) ^ 2)).fun_add
          (((hasDerivAt_id (0 : ℝ)).mul_const (1 / 2 : ℝ)).fun_mul
            ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (hasDerivAt_id 0)))).congr_deriv
          (by norm_num))] at hzero
    simp only [p, vec3_apply_2] at hzero; norm_num at hzero
  · set g : FirstOrderGerm := ⟨stdPlanarTriangle, ![1, 0, 0], fun _ ↦ 0⟩; intro hmod
    have hhedge := (isRsdMod_iff_edgePoint isAdmissibleShapePair_phi_theta g stdEdgeDirs
      hmod.1).mp hmod 1 2 0 (by decide) (1 / 2) ⟨by norm_num, by norm_num⟩
    have hH_eq : ∀ x : EuclideanSpace ℝ (Fin 2), rsdCorrection χ₀ χ₁ g stdEdgeDirs x =
        -(prop314CounterH0 (vec2 (1 - x 0 - x 1) (x 0)) * x 1 +
          prop314CounterH0 (vec2 (1 - x 0 - x 1) (x 1)) * x 0) := fun x ↦ by
      rw [rsdCorrection_def, sum_s3_eq]
      simp [rsdTerm_def, g, permBaryTriple_def, χ₀, derivWeight_std, stdEdgeDirs_def]; ring
    have hw0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - x 0 - x 1) :=
      (contDiff_const.sub h0).sub h1
    have hp : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 1 f →
        ContDiff ℝ 1 (fun x ↦ prop314CounterH0 (vec2 (1 - x 0 - x 1) (f x))) := fun hf ↦
      ((contDiff_const.mul (hw0.pow 2)).mul (hf.pow 2)).add
        ((hw0.mul hf).mul ((contDiff_const.sub hw0).sub hf))
    have hH_sm := funext hH_eq ▸ (((hp h0).mul h1).add ((hp h1).mul h0)).neg
    let y := edgePoint stdPlanarTriangle 1 2 (1 / 2)
    have hy_coord : y = vec2 (1 / 2) (1 / 2) :=
      vec2_ext (by simp [y, edgePoint_def]) (by simp [y, edgePoint_def]; norm_num)
    have hlhs : c1FDeriv g.tri.closedSimplex (rsdCorrection χ₀ χ₁ g stdEdgeDirs) y
        (stdEdgeDirs 0) = 1 / 2 := by
      refine c1FDeriv_apply_of_line (closedSimplex_subset_closure_interior g.tri) hH_sm
        (edgePoint_mem_closedSimplex g.tri 1 2 ⟨by norm_num, by norm_num⟩) (stdEdgeDirs 0) ?_
      rw [show (fun s : ℝ ↦ rsdCorrection χ₀ χ₁ g stdEdgeDirs (y + s • stdEdgeDirs 0)) =
          fun s ↦ (4 * s - 240 * s ^ 2) * (1 / 2 + s) ^ 3 from funext fun s ↦ by
        rw [hH_eq, hy_coord]; simp [stdEdgeDirs_def]; ring]
      exact ((((hasDerivAt_id (0 : ℝ)).const_mul 4).sub ((hasDerivAt_pow 2 0).const_mul 240)).mul
        (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).pow 3)).congr_deriv (by norm_num)
    rw [hlhs] at hhedge; simp [g] at hhedge

/-! ### 4. $C^2$ Regularity and Endpoint Derivative Discrepancies -/

/-- Piecewise quadratic $C^1([0, 1]) \setminus C^2([0, 1])$ tent-integral shape function with
triangular derivative $\psi_0'(t) = 4\min(t, 1 - t)$. -/
@[expose] noncomputable def tentShape (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * t ^ 2 else 1 - 2 * (1 - t) ^ 2

/-- Definitional unfolding of `tentShape`. -/
theorem tentShape_def :
    tentShape = fun t : ℝ ↦ if t ≤ 1 / 2 then 2 * t ^ 2 else 1 - 2 * (1 - t) ^ 2 := rfl

/-- Pointwise evaluation of `tentShape`. -/
@[simp] theorem tentShape_apply (t : ℝ) :
    tentShape t = if t ≤ 1 / 2 then 2 * t ^ 2 else 1 - 2 * (1 - t) ^ 2 := rfl

private noncomputable def tentShapeDeriv (t : ℝ) : ℝ := if t ≤ 1 / 2 then 4 * t else 4 * (1 - t)

private lemma tentShape_hasDerivAt (t : ℝ) : HasDerivAt tentShape (tentShapeDeriv t) t := by
  have hd_l : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) (4 * s) s := fun s ↦
    ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by ring)
  have hd_r : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 1 - 2 * (1 - r) ^ 2) (4 * (1 - s)) s := fun s ↦
    ((hasDerivAt_const s (1 : ℝ)).sub
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2 |>.const_mul 2)).congr_deriv
      (by simp; ring)
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · rw [tentShapeDeriv, ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
    exact (hd_l t).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
      fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr.le h)
  · rw [tentShapeDeriv, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hle : HasDerivWithinAt tentShape (4 * (1 / 2 : ℝ)) (Set.Iic (1 / 2)) (1 / 2) :=
      (hd_l (1 / 2)).hasDerivWithinAt.congr
        (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hge : HasDerivWithinAt tentShape (4 * (1 / 2 : ℝ)) (Set.Ici (1 / 2)) (1 / 2) :=
      ((hd_r (1 / 2)).hasDerivWithinAt.congr (fun s hs ↦ by
        simp only [tentShape_apply]; split_ifs with h
        · have heq : s = 1 / 2 := le_antisymm h hs; subst heq; norm_num
        · rfl) (by simp [tentShape_apply]; norm_num)).congr_deriv (by norm_num)
    simpa [Set.Iic_union_Ici] using hle.union hge
  · rw [tentShapeDeriv, ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)]
    exact (hd_r t).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
      fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd hr (not_lt.mpr h))

private lemma continuous_tentShapeDeriv : Continuous tentShapeDeriv := by
  have heq : tentShapeDeriv = fun t : ℝ ↦ min (4 * t) (4 * (1 - t)) := funext fun t ↦ by
    dsimp [tentShapeDeriv]; split_ifs with h
    · exact (min_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith)).symm
  exact heq ▸ (continuous_const.mul continuous_id).min
    (continuous_const.mul (continuous_const.sub continuous_id))

private lemma extDerivReal_tentShape {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extDerivReal (Set.Icc 0 1) tentShape t = tentShapeDeriv t :=
  extDerivReal_eq_of_continuousOn unitInterval_subset_closure_interior
    continuous_tentShapeDeriv.continuousOn (fun s _ ↦ tentShape_hasDerivAt s) ht

/-- `(tentShape, ThetaShape)` is an admissible pair of $C^1([0, 1])$ shape functions. -/
theorem isAdmissibleShapePair_tentShape_ThetaShape :
    IsAdmissibleShapePair tentShape ThetaShape := by
  refine ⟨⟨unitInterval_subset_closure_interior, (continuous_iff_continuousAt.mpr fun t ↦
      (tentShape_hasDerivAt t).continuousAt).continuousOn, tentShapeDeriv,
      continuous_tentShapeDeriv.continuousOn, fun t _ ↦ tentShape_hasDerivAt t⟩,
    isC1OnReal_ThetaShape, ?_, ?_, ThetaShape_zero, extDerivReal_ThetaShape_zero, ?_, ?_,
    ThetaShape_one⟩
  · simp [tentShape]
  · rw [extDerivReal_tentShape ⟨le_rfl, zero_le_one⟩]; simp [tentShapeDeriv]
  · rw [extDerivReal_tentShape ⟨zero_le_one, le_rfl⟩]; simp [tentShapeDeriv]; norm_num
  · simp [tentShape]; norm_num

/-- Because `tentShape'` has a corner at $t = 1/2$, no function in $C^1(\mathbb{R}_+^2)$ can
restrict to `tentShape'` along the interior segment $(t, 1 - t)$. -/
theorem not_exists_isC1On_edge_ext_tentShape :
    ¬ ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, IsC1On (nonnegOrthant 2) h ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, h (vec2 t (1 - t)) = extDerivReal (Set.Icc 0 1) tentShape t := by
  rintro ⟨h, hh, hedge⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 t (1 - t)
  have hint : γ (1 / 2) ∈ interior (nonnegOrthant 2) := by
    rw [interior_nonnegOrthant_eq_posOrthant]; intro q; fin_cases q <;> simp [γ]; norm_num
  have hcomp := (hasFDerivAt_c1FDeriv_of_isC1On_interior hh hint).comp_hasDerivAt (1 / 2)
    (vec2_edge_hasDerivAt (1 / 2))
  have h_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (h ∘ γ) t = tentShapeDeriv t := fun t ht ↦ by
    change h (vec2 t (1 - t)) = tentShapeDeriv t; rw [hedge t ht, extDerivReal_tentShape ht]
  have hd_left : HasDerivWithinAt (h ∘ γ) 4 (Set.Icc 0 (1 / 2)) (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 4).congr_deriv (by norm_num)).hasDerivWithinAt.congr
      (fun t ht ↦ by rw [h_eq t ⟨ht.1, by linarith [ht.2]⟩, tentShapeDeriv,
        ite_eq_left_iff.mpr fun hn ↦ absurd ht.2 hn]; rfl)
      (by rw [h_eq (1 / 2) ⟨by norm_num, by norm_num⟩, tentShapeDeriv,
        ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn]; norm_num)
  have hd_right : HasDerivWithinAt (h ∘ γ) (-4) (Set.Icc (1 / 2) 1) (1 / 2) :=
    ((((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 / 2))).const_mul 4
      |>.congr_deriv (by norm_num)).hasDerivWithinAt).congr
      (fun t ht ↦ by
        rw [h_eq t ⟨by linarith [ht.1], ht.2⟩, tentShapeDeriv]
        by_cases hle : t ≤ 1 / 2
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]; simp; linarith [le_antisymm hle ht.1]
        · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hle]; simp)
      (by rw [h_eq (1 / 2) ⟨by norm_num, by norm_num⟩, tentShapeDeriv,
        ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn]; norm_num)
  have heq_l := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2) ⟨by norm_num, le_rfl⟩).eq
      hcomp.hasDerivWithinAt hd_left)
  have heq_r := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 1) (1 / 2) ⟨le_rfl, by norm_num⟩).eq
      hcomp.hasDerivWithinAt hd_right)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at heq_l heq_r
  linarith

/-- No product functions $h_r(t_0, t_1) t_2$ with $h_r \in C_0^1(\mathbb{R}_+^2)$ form an RSD
rule for `(tentShape, ThetaShape)`. -/
theorem not_exists_prod_isRsdRule_tentShape :
    ¬ ∃ h₀ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsC0OneOn (nonnegOrthant 2) h₀ ∧ IsC0OneOn (nonnegOrthant 2) h₁ ∧
      IsRsdRule tentShape ThetaShape
        (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2)
        (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) := by
  rintro ⟨h₀, h₁, hh₀, _, Ω, hrule⟩
  refine not_exists_isC1On_edge_ext_tentShape ⟨h₀, hh₀.2.1, fun t ht ↦ ?_⟩
  have hmem := vec3_mem_simplex ht.1 (sub_nonneg.mpr ht.2) le_rfl (by ring)
  have hd := (hrule.extPartialDeriv_two ht).1
  rw [extPartialDeriv_prod_eq hrule.unitSimplex3_subset hrule.unitSimplex3Interior_subset_interior
      hrule.isC1On_left hh₀ 2 hmem,
    extPartialDeriv_prod_t2 hh₀.2.1 2 (unitSimplex3_subset_nonnegOrthant hmem)] at hd
  simpa using hd

/-- Cubic secondary shape function $\Psi_1(t) = t^3$, which is admissible with $\Phi$ yet has
$\Psi_1'(1) = 3 \ne 0$. -/
@[expose] def cubicRightShape (t : ℝ) : ℝ := t ^ 3

/-- Definitional unfolding of `cubicRightShape`. -/
theorem cubicRightShape_def : cubicRightShape = fun t : ℝ ↦ t ^ 3 := rfl

/-- Pointwise evaluation of `cubicRightShape`. -/
@[simp] theorem cubicRightShape_apply (t : ℝ) : cubicRightShape t = t ^ 3 := rfl

/-- `(PhiShape, cubicRightShape)` is an admissible pair of shape functions. -/
theorem isAdmissibleShapePair_PhiShape_cubicRightShape :
    IsAdmissibleShapePair PhiShape cubicRightShape := by
  have hsm : ContDiff ℝ 1 cubicRightShape := contDiff_id.pow 3
  refine ⟨isC1OnReal_PhiShape, IsC1OnReal.of_contDiff unitInterval_subset_closure_interior hsm,
    PhiShape_zero, extDerivReal_PhiShape_zero, by simp, ?_, extDerivReal_PhiShape_one,
    PhiShape_one, by simp⟩
  rw [extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior hsm
    ⟨le_rfl, zero_le_one⟩]
  change deriv (fun t : ℝ ↦ t ^ 3) 0 = 0; rw [(hasDerivAt_pow 3 (0 : ℝ)).deriv]; simp

/-- Because $\Psi_1'(1) = 3 \ne 0$, no product functions $h_r(t_0, t_1) t_2$ with
$h_r \in C_0^1(\mathbb{R}_+^2)$ form an RSD rule for `(PhiShape, cubicRightShape)`. -/
theorem not_exists_prod_isRsdRule_cubicRightShape :
    ¬ ∃ h₀ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsC0OneOn (nonnegOrthant 2) h₀ ∧ IsC0OneOn (nonnegOrthant 2) h₁ ∧
      IsRsdRule PhiShape cubicRightShape
        (fun x ↦ h₀ (vec2 (x 0) (x 1)) * x 2)
        (fun x ↦ h₁ (vec2 (x 0) (x 1)) * x 2) := by
  rintro ⟨_, h₁, _, hh₁, Ω, hrule⟩
  have h1_edge : ∀ t ∈ Set.Icc (0 : ℝ) 1, h₁ (vec2 t (1 - t)) = 3 * t ^ 2 * (1 - t) := by
    intro t ht
    have hmem := vec3_mem_simplex ht.1 (sub_nonneg.mpr ht.2) le_rfl (by ring)
    have hd := (hrule.extPartialDeriv_two ht).2
    have hsm : ContDiff ℝ 1 cubicRightShape := contDiff_id.pow 3
    rw [extPartialDeriv_prod_eq hrule.unitSimplex3_subset
        hrule.unitSimplex3Interior_subset_interior hrule.isC1On_right hh₁ 2 hmem,
      extPartialDeriv_prod_t2 hh₁.2.1 2 (unitSimplex3_subset_nonnegOrthant hmem),
      extDerivReal_eq_deriv_of_contDiff unitInterval_subset_closure_interior hsm ht] at hd
    rw [show deriv cubicRightShape t = 3 * t ^ 2 by
      change deriv (fun s : ℝ ↦ s ^ 3) t = 3 * t ^ 2; rw [(hasDerivAt_pow 3 t).deriv]; norm_num]
      at hd
    simpa using hd
  have hd1_ioo : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      extPartialDeriv (nonnegOrthant 2) h₁ 1 (vec2 u 0) = 0 := fun u hu ↦ by
    have hp_edge : vec3 u 0 (1 - u) ∈ unitSimplex3Edge 1 :=
      ⟨vec3_mem_simplex hu.1.le le_rfl (sub_nonneg.mpr hu.2.le) (by ring), rfl⟩
    have hz := (hrule.extPartialDeriv_edge_zero_one (Or.inr hp_edge) 1).2
    rw [extPartialDeriv_prod_eq hrule.unitSimplex3_subset
        hrule.unitSimplex3Interior_subset_interior hrule.isC1On_right hh₁ 1 hp_edge.1,
      extPartialDeriv_prod_t2 hh₁.2.1 1 (unitSimplex3_subset_nonnegOrthant hp_edge.1)] at hz
    simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2, mul_eq_zero] at hz
    exact hz.resolve_right (by linarith [hu.2])
  have hv10 := vec2_mem_orthant zero_le_one le_rfl
  have hd1_one : extPartialDeriv (nonnegOrthant 2) h₁ 1 (vec2 1 0) = 0 :=
    eq_zero_of_Ioo ((hh₁.2.1.continuousOn_extPartialDeriv 1).comp
      ((continuous_id.smul (continuous_const (y := vec2 1 0))).congr fun u ↦
        vec2_ext (by simp) (by simp)).continuousOn fun u hu ↦ vec2_mem_orthant hu.1 le_rfl)
      hd1_ioo ⟨zero_le_one, le_rfl⟩
  have hd0_one : extPartialDeriv (nonnegOrthant 2) h₁ 0 (vec2 1 0) = 0 := by
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ vec2 u 0
    have hγ₀_d : HasDerivWithinAt γ₀ (vec2 1 0) (Set.Icc 0 1) 1 := by
      rw [show γ₀ = fun u : ℝ ↦ vec2 0 0 + u • vec2 1 0 from
        funext fun u ↦ vec2_ext (by simp [γ₀]) (by simp [γ₀])]
      exact (line_hasDerivAt (vec2 0 0) (vec2 1 0) 1).hasDerivWithinAt
    have hcomp := (hasFDerivWithinAt_c1FDeriv_of_convex (convex_nonnegOrthant 2) hh₁.2.1
      (show γ₀ 1 ∈ nonnegOrthant 2 by simp [γ₀, hv10])).comp_hasDerivWithinAt 1 hγ₀_d
      (fun u hu ↦ vec2_mem_orthant hu.1 le_rfl)
    have hzero : HasDerivWithinAt (h₁ ∘ γ₀) 0 (Set.Icc 0 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Set.Icc 0 1) 0).congr
        (fun u hu ↦ hh₁.2.2 (vec2 u 0) (frontier_nonnegOrthant 2 ▸
          ⟨vec2_mem_orthant hu.1 le_rfl, 1, by simp⟩))
        (hh₁.2.2 (vec2 1 0) (frontier_nonnegOrthant 2 ▸ ⟨hv10, 1, by simp⟩))
    simpa [c1FDeriv_apply, γ₀] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq hcomp hzero)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ vec2 t (1 - t)
  have hf1 : HasFDerivWithinAt h₁ (c1FDeriv (nonnegOrthant 2) h₁ (γ 1))
      (nonnegOrthant 2) (γ 1) := by
    rw [show γ 1 = vec2 1 0 from vec2_ext (by simp [γ]) (by simp [γ])]
    exact hasFDerivWithinAt_c1FDeriv_of_convex (convex_nonnegOrthant 2) hh₁.2.1 hv10
  have hcomp := hf1.comp_hasDerivWithinAt 1
    ((vec2_edge_hasDerivAt 1).hasDerivWithinAt (s := Set.Icc 0 1))
    (fun _ ht ↦ vec2_mem_orthant ht.1 (sub_nonneg.mpr ht.2))
  have hpoly_d : HasDerivWithinAt (h₁ ∘ γ) (-3 : ℝ) (Set.Icc 0 1) 1 :=
    ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).mul
      ((hasDerivAt_const (1 : ℝ) 1).sub (hasDerivAt_id 1)) |>.congr_deriv
      (by norm_num)).hasDerivWithinAt (s := Set.Icc 0 1)).congr
      (fun t ht ↦ h1_edge t ht) (h1_edge 1 ⟨zero_le_one, le_rfl⟩)
  have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    ((uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq hcomp hpoly_d)
  simp only [c1FDeriv_apply, Fin.sum_univ_two, γ, sub_self, hd0_one, hd1_one,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul,
    vec2_apply_zero, vec2_apply_one] at heq
  norm_num at heq

/-! ### 5. Symmetrization Weighting and Range-Shift Proof Discrepancies -/

/-- Omitting the factor `1 / 2` in front of $\chi_0^{[s]}$ in the symmetrized constant-unit
expansion yields `37 / 27` instead of `1` at the centroid of `stdPlanarTriangle`. -/
theorem cor412_literal_eq414_counterexample :
    let x := (1 / 3 : ℝ) • stdPlanarTriangle.points 0 +
      (1 / 3 : ℝ) • stdPlanarTriangle.points 1 +
      (1 / 3 : ℝ) • stdPlanarTriangle.points 2
    x ∈ stdPlanarTriangle.closedSimplex ∧
    rsdInterp PhiShape ThetaShape (chiSymm chiEx315a₀) chiEx315a₁
      (FirstOrderGerm.constGerm stdPlanarTriangle 1) stdEdgeDirs x = 1 ∧
    sum_s3 (fun l m n ↦ (1 / 2 : ℝ) * PhiShape (baryWeight stdPlanarTriangle l x) +
      chiSymm chiEx315a₀ (permBaryTriple stdPlanarTriangle l m n x)) = 37 / 27 := by
  dsimp only
  let x := (1 / 3 : ℝ) • stdPlanarTriangle.points 0 +
    (1 / 3 : ℝ) • stdPlanarTriangle.points 1 + (1 / 3 : ℝ) • stdPlanarTriangle.points 2
  have hx_coord : x = vec2 (1 / 3) (1 / 3) := vec2_ext (by simp [x]) (by simp [x])
  have hbw : ∀ k : Fin 3, baryWeight stdPlanarTriangle k x = 1 / 3 := fun k ↦ by
    fin_cases k <;> simp [hx_coord]; norm_num
  refine ⟨(mem_closedSimplex_iff_baryWeight_nonneg stdPlanarTriangle x).mpr fun k ↦ by
      rw [hbw k]; norm_num, ?_, ?_⟩
  · rw [rsdInterp_chiSymm_constGerm_one PhiShape ThetaShape chiEx315a₀ chiEx315a₁
      stdPlanarTriangle isTransversalEdgeDirs_stdEdgeDirs x, sum_s3_eq]
    simp [permBaryTriple_def, chiSymm_def, chiEx315a₀_def, PhiShape_def, hbw]; norm_num
  · rw [sum_s3_eq]
    simp only [permBaryTriple_def, chiSymm_def, chiEx315a₀_def, PhiShape_def, vec3_apply_0,
      vec3_apply_1, vec3_apply_2]
    norm_num

/-- Adding the symmetric interior bubble $27 t_0^2 t_1^2 t_2^2$ preserves the RSD rule on
$\mathbb{R}_+^3$ while violating the range shift property, and both the literal un-weighted
correction (`1 / 6` with un-halved $\chi_0^{[s]}$) and the un-damped radial correction fail to
restore `HasRangeShift` or continuity at $0$. -/
theorem thm415_literal_proof_formula_counterexample :
    let χ₀Perturb : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun t ↦ chiEx315a₀ t + 27 * t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2
    let δLit : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
      sum_s3 (fun l m n ↦ 1 / 6 - (1 / 2 : ℝ) * PhiShape (t l) -
        chiSymm χ₀Perturb (vec3 (t l) (t m) (t n)))
    let δTrue : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
      sum_s3 (fun l m n ↦ 1 / 6 - (1 / 2 : ℝ) * PhiShape (t l) -
        (1 / 2 : ℝ) * chiSymm χ₀Perturb (vec3 (t l) (t m) (t n)))
    let δHat0 : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ := fun δ t ↦
      if t 0 + t 1 + t 2 = 0 then 0 else δ ((t 0 + t 1 + t 2)⁻¹ • t)
    IsRsdRuleOn (nonnegOrthant 3) PhiShape ThetaShape χ₀Perturb chiEx315a₁ ∧
    chiSymm χ₀Perturb = χ₀Perturb ∧
    ¬ HasRangeShift PhiShape ThetaShape
        (chiSymm χ₀Perturb + (1 / 6 : ℝ) • δHat0 δLit) chiEx315a₁ ∧
    ¬ HasRangeShift PhiShape ThetaShape
        (chiSymm χ₀Perturb + (1 / 6 : ℝ) • δHat0 δTrue) chiEx315a₁ ∧
    ¬ ContinuousOn (δHat0 δTrue) (nonnegOrthant 3) := by
  dsimp only
  let μ : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ t 0 * t 1 * t 2
  let p6 : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ 27 * t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2
  let χ₀Perturb : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦ chiEx315a₀ t + p6 t
  have hμ_sm : ContDiff ℝ 1 μ :=
    ((contDiff_coord3 0).mul (contDiff_coord3 1)).mul (contDiff_coord3 2)
  have hp6_eq : p6 = fun t ↦ 27 * (μ t) ^ 2 := funext fun t ↦ by dsimp [p6, μ]; ring
  have hp6_sm : ContDiff ℝ 1 p6 := hp6_eq ▸ contDiff_const.mul (hμ_sm.pow 2)
  have hp6_c1 : IsC1On (nonnegOrthant 3) p6 :=
    IsC1On.of_contDiff (nonnegOrthant_subset_closure_interior 3) hp6_sm
  have hp6_zero : ∀ t : EuclideanSpace ℝ (Fin 3), (∃ q : Fin 3, t q = 0) → p6 t = 0 := by
    rintro t ⟨q, hq⟩
    fin_cases q
    · simp [p6, show t 0 = 0 from hq]
    · simp [p6, show t 1 = 0 from hq]
    · simp [p6, show t 2 = 0 from hq]
  have hp6_pd : ∀ m : Fin 3, ∀ t ∈ nonnegOrthant 3,
      (∃ q : Fin 3, t q = 0) → extPartialDeriv (nonnegOrthant 3) p6 m t = 0 := by
    rintro m t ht ⟨q, hq⟩
    have hμ0 : μ t = 0 := by
      fin_cases q
      · simp [μ, show t 0 = 0 from hq]
      · simp [μ, show t 1 = 0 from hq]
      · simp [μ, show t 2 = 0 from hq]
    rw [← c1FDeriv_single (nonnegOrthant 3) p6 t m]
    refine c1FDeriv_apply_of_line (nonnegOrthant_subset_closure_interior 3) hp6_sm ht _ ?_
    have hd := ((hasDerivAt_comp_line hμ_sm t (EuclideanSpace.single m (1 : ℝ))).pow 2).const_mul 27
    rw [hp6_eq]; simpa [hμ0] using hd
  have hbase := isRsdRuleOn_ex315a
  have hrule_p : IsRsdRuleOn (nonnegOrthant 3) PhiShape ThetaShape χ₀Perturb chiEx315a₁ := by
    change IsRsdRuleOn (nonnegOrthant 3) PhiShape ThetaShape (chiEx315a₀ + p6) chiEx315a₁
    refine ⟨hbase.isAdmissibleShapePair, hbase.unitSimplex3_subset,
      hbase.unitSimplex3Interior_subset_interior, hbase.isC1On_left.add hp6_c1,
      hbase.isC1On_right,
      fun k t ht ↦ ⟨by change chiEx315a₀ t + p6 t = 0
                       rw [(hbase.eq_zero_edge ht).1, hp6_zero t ⟨k, ht.2⟩, zero_add],
                    (hbase.eq_zero_edge ht).2⟩,
      fun t ht ↦ ?_, fun t ht m ↦ ?_, fun t ht m hm ↦ ?_⟩
    · have hmem := unitSimplex3_subset_nonnegOrthant
        (vec3_mem_simplex ht.1 (sub_nonneg.mpr ht.2) le_rfl (by ring))
      exact ⟨by rw [extPartialDeriv_add hbase.isC1On_left hp6_c1 2 hmem,
          (hbase.extPartialDeriv_two ht).1, hp6_pd 2 _ hmem ⟨2, rfl⟩, add_zero],
        (hbase.extPartialDeriv_two ht).2⟩
    · have hmem := unitSimplex3_subset_nonnegOrthant (Or.elim ht (·.1) (·.1))
      exact ⟨by rw [extPartialDeriv_add hbase.isC1On_left hp6_c1 m hmem,
          (hbase.extPartialDeriv_edge_zero_one ht m).1,
          hp6_pd m t hmem (Or.elim ht (fun h ↦ ⟨0, h.2⟩) (fun h ↦ ⟨1, h.2⟩)), add_zero],
        (hbase.extPartialDeriv_edge_zero_one ht m).2⟩
    · have hmem := unitSimplex3_subset_nonnegOrthant ht.1
      exact ⟨by rw [extPartialDeriv_add hbase.isC1On_left hp6_c1 m hmem,
          (hbase.extPartialDeriv_edge_two ht hm).1, hp6_pd m t hmem ⟨2, ht.2⟩, add_zero],
        (hbase.extPartialDeriv_edge_two ht hm).2⟩
  have hsym_p : chiSymm χ₀Perturb = χ₀Perturb := funext fun t ↦ by
    simp only [chiSymm_def, χ₀Perturb, p6, chiEx315a₀_def, vec3_apply_0, vec3_apply_1,
      vec3_apply_2]; ring
  let δLit : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    sum_s3 (fun l m n ↦ 1 / 6 - (1 / 2 : ℝ) * PhiShape (t l) -
      chiSymm χ₀Perturb (vec3 (t l) (t m) (t n)))
  let δTrue : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    sum_s3 (fun l m n ↦ 1 / 6 - (1 / 2 : ℝ) * PhiShape (t l) -
      (1 / 2 : ℝ) * chiSymm χ₀Perturb (vec3 (t l) (t m) (t n)))
  let δHat0 : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ := fun δ t ↦
    if t 0 + t 1 + t 2 = 0 then 0 else δ ((t 0 + t 1 + t 2)⁻¹ • t)
  let x := vec2 (1 / 3) (1 / 3)
  have hbw : ∀ k : Fin 3, baryWeight stdPlanarTriangle k x = 1 / 3 := fun k ↦ by
    fin_cases k <;> simp [x]; norm_num
  have hx_mem : x ∈ stdPlanarTriangle.closedSimplex :=
    (mem_closedSimplex_iff_baryWeight_nonneg stdPlanarTriangle x).mpr fun k ↦ by
      rw [hbw k]; norm_num
  have h_eval_rsd : ∀ δ : EuclideanSpace ℝ (Fin 3) → ℝ,
      rsdInterp PhiShape ThetaShape (chiSymm χ₀Perturb + (1 / 6 : ℝ) • δHat0 δ) chiEx315a₁
        (FirstOrderGerm.constGerm stdPlanarTriangle 1) stdEdgeDirs x =
      17 / 27 + 3 * (13 / 81 + (1 / 6) * δ (vec3 (1 / 3) (1 / 3) (1 / 3))) := fun δ ↦ by
    rw [rsdInterp_constGerm_one_grouped, Fin.sum_univ_three]
    have hrat : ∀ n : Fin 3,
        derivWeight stdPlanarTriangle (n + 1) (stdEdgeDirs n) /
            derivWeight stdPlanarTriangle n (stdEdgeDirs n) +
          derivWeight stdPlanarTriangle (n + 2) (stdEdgeDirs n) /
            derivWeight stdPlanarTriangle n (stdEdgeDirs n) = -1 := fun n ↦ by
      fin_cases n <;> simp [derivWeight_std, stdEdgeDirs_def]; norm_num
    have hperm_c : ∀ l m n : Fin 3,
        permBaryTriple stdPlanarTriangle l m n x = vec3 (1 / 3) (1 / 3) (1 / 3) := fun l m n ↦
      vec3_ext (by simp [permBaryTriple_def, hbw]) (by simp [permBaryTriple_def, hbw])
        (by simp [permBaryTriple_def, hbw])
    have hval_c : (chiSymm χ₀Perturb + (1 / 6 : ℝ) • δHat0 δ) (vec3 (1 / 3) (1 / 3) (1 / 3)) =
        13 / 81 + (1 / 6) * δ (vec3 (1 / 3) (1 / 3) (1 / 3)) := by
      have hs1 : (vec3 (1 / 3) (1 / 3) (1 / 3) : EuclideanSpace ℝ (Fin 3)) 0 +
          (vec3 (1 / 3) (1 / 3) (1 / 3) : EuclideanSpace ℝ (Fin 3)) 1 +
          (vec3 (1 / 3) (1 / 3) (1 / 3) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp; norm_num
      have hδ1 : δHat0 δ (vec3 (1 / 3) (1 / 3) (1 / 3)) = δ (vec3 (1 / 3) (1 / 3) (1 / 3)) := by
        dsimp only [δHat0]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (hs1.symm.trans h) one_ne_zero, hs1, inv_one,
          one_smul]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hδ1, hsym_p]
      simp [χ₀Perturb, p6, chiEx315a₀_def]; norm_num
    simp only [hbw, hperm_c, hval_c, ← add_mul, hrat, PhiShape_def]; ring
  have hδLit_c : δLit (vec3 (1 / 3) (1 / 3) (1 / 3)) = -16 / 27 := by
    simp [δLit, sum_s3_eq, chiSymm_def, χ₀Perturb, p6, chiEx315a₀_def, PhiShape_def]; norm_num
  have hδTrue_c : δTrue (vec3 (1 / 3) (1 / 3) (1 / 3)) = -1 / 9 := by
    simp [δTrue, sum_s3_eq, chiSymm_def, χ₀Perturb, p6, chiEx315a₀_def, PhiShape_def]; norm_num
  refine ⟨hrule_p, hsym_p, ?_, ?_, ?_⟩
  · intro hrs
    have h1 := hrs stdPlanarTriangle stdEdgeDirs isTransversalEdgeDirs_stdEdgeDirs x hx_mem
    rw [h_eval_rsd δLit, hδLit_c] at h1; norm_num at h1
  · intro hrs
    have h1 := hrs stdPlanarTriangle stdEdgeDirs isTransversalEdgeDirs_stdEdgeDirs x hx_mem
    rw [h_eval_rsd δTrue, hδTrue_c] at h1; norm_num at h1
  · intro hcont
    have hray_eq : ∀ v : EuclideanSpace ℝ (Fin 3), v ∈ unitSimplex3 →
        δTrue v = δHat0 δTrue 0 := fun v hv ↦ by
      have ht := (hcont 0 (fun _ ↦ le_rfl)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using tendsto_add_smul_nhdsGT (0 : EuclideanSpace ℝ (Fin 3)) v)
          (eventually_nhdsWithin_of_forall fun r hr q ↦ mul_nonneg (le_of_lt hr) (hv.1 q)))
      have hev : (fun r : ℝ ↦ δHat0 δTrue (r • v)) =ᶠ[𝓝[>] 0] fun _ ↦ δTrue v :=
        eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hs : (r • v) 0 + (r • v) 1 + (r • v) 2 = r := by
            have := hv.2; simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add, this]
            exact mul_one r
          simp only [δHat0, hs, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hr), smul_smul,
            inv_mul_cancel₀ (ne_of_gt hr), one_smul]
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht
    have h1 := hray_eq (vec3 1 0 0) (vec3_mem_simplex zero_le_one le_rfl le_rfl (by norm_num))
    have h2 := hray_eq (vec3 (1 / 3) (1 / 3) (1 / 3))
      (vec3_mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have h0 : δTrue (vec3 1 0 0) = 0 := by
      simp [δTrue, sum_s3_eq, chiSymm_def, χ₀Perturb, p6, chiEx315a₀_def, PhiShape_def]; norm_num
    linarith [h0, hδTrue_c]

/-! ### 6. Duplicated-Term Factor Identity Counterexample and Inconsistency -/

/-- On the degree-6 affinity-invariant RSD rule, repeating $\chi_0(t_1, t_2, t_0)$ instead of
$\chi_0(t_2, t_0, t_1)$ on the right-hand side fails at $t = (1/2, 1/6, 1/3) \in \Delta_3$. -/
theorem cor513_literal_eq514_ex515_false :
    let t := vec3 (1 / 2) (1 / 6) (1 / 3)
    t ∈ unitSimplex3 ∧
    chiEx315a₀ (vec3 (t 2) (t 0) (t 1)) * phiEx515 (vec3 (t 2) (t 0) (t 1)) +
      chiEx315a₀ (vec3 (t 1) (t 0) (t 2)) * phiEx515 (vec3 (t 1) (t 0) (t 2)) ≠
    t 0 * (chiEx315a₀ (vec3 (t 0) (t 1) (t 2)) + chiEx315a₀ (vec3 (t 1) (t 2) (t 0)) +
      chiEx315a₀ (vec3 (t 1) (t 2) (t 0))) := by
  dsimp only; refine ⟨vec3_mem_simplex (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp [chiEx315a₀_def, phiEx515_def]; norm_num

private lemma tendsto_chi_ray_div {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {χ : EuclideanSpace ℝ (Fin 3) → ℝ} (hsub : unitSimplex3 ⊆ Ω)
    (hint : unitSimplex3Interior ⊆ interior Ω) (hχ : IsC1On Ω χ)
    {p₀ v : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ unitSimplex3) (hz : χ p₀ = 0)
    {δ : ℝ} (hδ : 0 < δ) (hray : ∀ s ∈ Set.Ioo 0 δ, p₀ + s • v ∈ unitSimplex3Interior) :
    Tendsto (fun s : ℝ ↦ χ (p₀ + s • v) / s) (𝓝[>] 0)
      (𝓝 (∑ m : Fin 3, extPartialDeriv Ω χ m p₀ * v m)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p₀ + s • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝[Ω] p₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_add_smul_nhdsGT p₀ v)
      (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun _ hr ↦
        hsub (unitSimplex3Interior_subset_unitSimplex3 (hray _ hr)))
  have hslope_lim : Tendsto (fun r : ℝ ↦ c1FDeriv Ω χ (γ r) v) (𝓝[>] 0)
      (𝓝 (c1FDeriv Ω χ p₀ v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp
      (hχ.continuousOn_c1FDeriv p₀ (hsub hp₀)).tendsto).comp hγ_lim
  rw [← c1FDeriv_apply, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_lim ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun {s} hs0 hsd ↦ ?_⟩
  have hslt : s < min δ δ' := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs0] at hsd
  have hs_mem : s ∈ Set.Ioo 0 δ := ⟨hs0, hslt.trans_le (min_le_left _ _)⟩
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (χ ∘ γ) (fun r ↦ c1FDeriv Ω χ (γ r) v)
    hs0 ((hχ.continuousOn.mono hsub).comp hγ_cont.continuousOn fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · simpa [γ] using hp₀
      · exact unitSimplex3Interior_subset_unitSimplex3 (hray r ⟨hr0, hr.2.trans_lt hs_mem.2⟩))
    (fun r hr ↦ (hasFDerivAt_c1FDeriv_of_isC1On_interior hχ
      (hint (hray r ⟨hr.1, hr.2.trans hs_mem.2⟩))).comp_hasDerivAt r (line_hasDerivAt p₀ v r))
  simp only [Function.comp_def, γ, zero_smul, add_zero, hz, sub_zero] at hce
  rw [← hce]
  exact hball hc.1 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans (hslt.trans_le (min_le_right _ _)))

private lemma tendsto_chi_edge01_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (k : Fin 3) (hk : k = 0 ∨ k = 1)
    {p₀ v : EuclideanSpace ℝ (Fin 3)}
    (he : p₀ ∈ unitSimplex3Edge k) {δ : ℝ} (hδ : 0 < δ)
    (hray : ∀ s ∈ Set.Ioo 0 δ, p₀ + s • v ∈ unitSimplex3Interior) :
    Tendsto (fun s : ℝ ↦ χ₀ (p₀ + s • v) / s) (𝓝[>] 0) (𝓝 0) := by
  have he01 : p₀ ∈ unitSimplex3Edge 0 ∪ unitSimplex3Edge 1 :=
    hk.elim (fun h ↦ Or.inl (h ▸ he)) (fun h ↦ Or.inr (h ▸ he))
  simpa [Fin.sum_univ_three, (hrule.extPartialDeriv_edge_zero_one he01 0).1,
    (hrule.extPartialDeriv_edge_zero_one he01 1).1,
    (hrule.extPartialDeriv_edge_zero_one he01 2).1] using
    tendsto_chi_ray_div hrule.unitSimplex3_subset hrule.unitSimplex3Interior_subset_interior
      hrule.isC1On_left he.1 (hrule.eq_zero_edge he).1 hδ hray

private lemma tendsto_chi_edge2 {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv2 : v 2 = 1) {δ : ℝ} (hδ : 0 < δ)
    (hray : ∀ s ∈ Set.Ioo 0 δ, vec3 a (1 - a) 0 + s • v ∈ unitSimplex3Interior) :
    Tendsto (fun s : ℝ ↦ χ₀ (vec3 a (1 - a) 0 + s • v) / s) (𝓝[>] 0)
      (𝓝 (extDerivReal (Set.Icc 0 1) ψ₀ a)) := by
  have he : vec3 a (1 - a) 0 ∈ unitSimplex3Edge 2 :=
    ⟨vec3_mem_simplex ha.1 (sub_nonneg.mpr ha.2) le_rfl (by ring), rfl⟩
  have hl := tendsto_chi_ray_div hrule.unitSimplex3_subset
    hrule.unitSimplex3Interior_subset_interior hrule.isC1On_left he.1
    (hrule.eq_zero_edge he).1 hδ hray
  rw [Fin.sum_univ_three, (hrule.extPartialDeriv_edge_two he (by decide)).1,
    (hrule.extPartialDeriv_edge_two he (by decide)).1, (hrule.extPartialDeriv_two ha).1, hv2]
    at hl
  simpa using hl

/-- For any range-shift RSD rule `[ψ₀, ψ₁, χ₀, χ₁]` and continuous function $\varphi$ on
$\Delta_3$, the duplicated-term identity fails to hold identically on $\Delta_3$. -/
theorem cor513_literal_eq514_inconsistent {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hrs : HasRangeShift ψ₀ ψ₁ χ₀ χ₁)
    (hφ : ContinuousOn φ unitSimplex3) :
    ¬ ∀ t ∈ unitSimplex3,
      χ₀ (vec3 (t 2) (t 0) (t 1)) * φ (vec3 (t 2) (t 0) (t 1)) +
        χ₀ (vec3 (t 1) (t 0) (t 2)) * φ (vec3 (t 1) (t 0) (t 2)) =
      t 0 * (χ₀ (vec3 (t 0) (t 1) (t 2)) + χ₀ (vec3 (t 1) (t 2) (t 0)) +
        χ₀ (vec3 (t 1) (t 2) (t 0))) := by
  intro hall
  have hsym_ψ := ((hasRangeShift_iff_symm_and_sum hrule).mp hrs).1
  have hray_int : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      vec3 a b c ∈ unitSimplex3Interior := fun {a b c} ha hb hc hs ↦
    ⟨vec3_mem_simplex ha.le hb.le hc.le hs, fun q ↦ by fin_cases q <;> simp [ha, hb, hc]⟩
  have hd_oo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, extDerivReal (Set.Icc 0 1) ψ₀ t = 0 := fun t ht ↦ by
    let δ : ℝ := min t ((1 - t) / 2)
    have hδ : 0 < δ := lt_min ht.1 (half_pos (sub_pos.mpr ht.2))
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hrem : ∀ s ∈ Set.Ioo 0 δ, 0 < 1 - t - s := fun _ hs ↦
      by linarith [ht.2, hs.2.trans_le (min_le_right _ _)]
    have hφ_lim : ∀ (p₀ v : EuclideanSpace ℝ (Fin 3)), p₀ ∈ unitSimplex3 →
        (∀ s ∈ Set.Ioo 0 δ, p₀ + s • v ∈ unitSimplex3) →
        Tendsto (fun s : ℝ ↦ φ (p₀ + s • v)) (𝓝[>] 0) (𝓝 (φ p₀)) := fun p₀ v hp₀ hsub ↦
      (hφ p₀ hp₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_add_smul_nhdsGT p₀ v) (eventually_of_mem (Ioo_mem_nhdsGT hδ) hsub))
    have e_a : ∀ s, vec3 0 t (1 - t) + s • vec3 1 0 (-1) = vec3 s t (1 - t - s) := fun s ↦
      vec3_ext (by simp) (by simp) (by simp; ring)
    have e_b : ∀ s, vec3 (1 - t) (1 - (1 - t)) 0 + s • vec3 (-1) 0 1 =
        vec3 (1 - t - s) t s := fun s ↦ vec3_ext (by simp; ring) (by simp) (by simp)
    have e_c : ∀ s, vec3 t (1 - t) 0 + s • vec3 0 (-1) 1 = vec3 t (1 - t - s) s := fun s ↦
      vec3_ext (by simp) (by simp; ring) (by simp)
    have e_d : ∀ s, vec3 (1 - t) 0 t + s • vec3 (-1) 1 0 = vec3 (1 - t - s) s t := fun s ↦
      vec3_ext (by simp; ring) (by simp) (by simp)
    have e_e : ∀ s, vec3 t 0 (1 - t) + s • vec3 0 1 (-1) = vec3 t s (1 - t - s) := fun s ↦
      vec3_ext (by simp) (by simp) (by simp; ring)
    have e_f : ∀ s, vec3 0 (1 - t) t + s • vec3 1 (-1) 0 = vec3 s (1 - t - s) t := fun s ↦
      vec3_ext (by simp) (by simp; ring) (by simp)
    have hlim_a := (tendsto_chi_edge01_zero hrule 0 (Or.inl rfl)
      ⟨vec3_mem_simplex le_rfl ht.1.le (sub_nonneg.mpr ht.2.le) (by ring), rfl⟩ hδ
      fun s hs ↦ (e_a s).symm ▸ hray_int hs.1 ht.1 (hrem s hs) (by ring)).congr
        (fun s ↦ by rw [e_a])
    have hlim_b : Tendsto (fun s : ℝ ↦ χ₀ (vec3 (1 - t - s) t s) / s) (𝓝[>] 0)
        (𝓝 (extDerivReal (Set.Icc 0 1) ψ₀ t)) := by
      have h := (tendsto_chi_edge2 hrule ⟨sub_nonneg.mpr ht.2.le, by linarith [ht.1]⟩
        (v := vec3 (-1) 0 1) rfl hδ
        fun s hs ↦ (e_b s).symm ▸ hray_int (hrem s hs) ht.1 hs.1 (by ring)).congr
          (fun s ↦ by rw [e_b])
      rwa [← (hsym_ψ t ht_icc).2] at h
    have hlim_c := (tendsto_chi_edge2 hrule ht_icc (v := vec3 0 (-1) 1) rfl hδ
      fun s hs ↦ (e_c s).symm ▸ hray_int ht.1 (hrem s hs) hs.1 (by ring)).congr
        (fun s ↦ by rw [e_c])
    have hlim_d := (tendsto_chi_edge01_zero hrule 1 (Or.inr rfl)
      ⟨vec3_mem_simplex (sub_nonneg.mpr ht.2.le) le_rfl ht.1.le (by ring), rfl⟩ hδ
      fun s hs ↦ (e_d s).symm ▸ hray_int (hrem s hs) hs.1 ht.1 (by ring)).congr
        (fun s ↦ by rw [e_d])
    have hlim_e := (tendsto_chi_edge01_zero hrule 1 (Or.inr rfl)
      ⟨vec3_mem_simplex ht.1.le le_rfl (sub_nonneg.mpr ht.2.le) (by ring), rfl⟩ hδ
      fun s hs ↦ (e_e s).symm ▸ hray_int ht.1 hs.1 (hrem s hs) (by ring)).congr
        (fun s ↦ by rw [e_e])
    have hlim_f := (tendsto_chi_edge01_zero hrule 0 (Or.inl rfl)
      ⟨vec3_mem_simplex le_rfl (sub_nonneg.mpr ht.2.le) ht.1.le (by ring), rfl⟩ hδ
      fun s hs ↦ (e_f s).symm ▸ hray_int hs.1 (hrem s hs) ht.1 (by ring)).congr
        (fun s ↦ by rw [e_f])
    have hφ_a := (hφ_lim (vec3 0 t (1 - t)) (vec3 1 0 (-1))
      (vec3_mem_simplex le_rfl ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)) fun s hs ↦
      (e_a s).symm ▸ unitSimplex3Interior_subset_unitSimplex3
        (hray_int hs.1 ht.1 (hrem s hs) (by ring))).congr (fun s ↦ by rw [e_a])
    have hφ_b := (hφ_lim (vec3 (1 - t) (1 - (1 - t)) 0) (vec3 (-1) 0 1)
      (vec3_mem_simplex (sub_nonneg.mpr ht.2.le) (by simp only [sub_sub_cancel]; exact ht.1.le)
        le_rfl (by ring))
      fun s hs ↦ (e_b s).symm ▸ unitSimplex3Interior_subset_unitSimplex3
        (hray_int (hrem s hs) ht.1 hs.1 (by ring))).congr (fun s ↦ by rw [e_b])
    have hφ_b' : Tendsto (fun s : ℝ ↦ φ (vec3 (1 - t - s) t s)) (𝓝[>] 0)
        (𝓝 (φ (vec3 (1 - t) t 0))) := by simpa using hφ_b
    have heq1 : t * extDerivReal (Set.Icc 0 1) ψ₀ t =
        extDerivReal (Set.Icc 0 1) ψ₀ t * φ (vec3 (1 - t) t 0) := by
      have ht1 := tendsto_nhds_unique (((hlim_a.mul hφ_a).add (hlim_b.mul hφ_b')).congr' ?_)
        ((tendsto_const_nhds (x := t)).mul ((hlim_c.add hlim_d).add hlim_d))
      · linarith
      · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
        have hq := hall (vec3 t (1 - t - s) s)
          (unitSimplex3Interior_subset_unitSimplex3 (hray_int ht.1 (hrem s hs) hs.1 (by ring)))
        simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2] at hq
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hq]; ring
    have heq2 : (0 : ℝ) = extDerivReal (Set.Icc 0 1) ψ₀ t * φ (vec3 (1 - t) t 0) := by
      have ht2 := tendsto_nhds_unique (((hlim_b.mul hφ_b').add (hlim_a.mul hφ_a)).congr' ?_)
        ((tendsto_const_nhds (x := t)).mul ((hlim_e.add hlim_f).add hlim_f))
      · linarith
      · filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
        have hq := hall (vec3 t s (1 - t - s))
          (unitSimplex3Interior_subset_unitSimplex3 (hray_int ht.1 hs.1 (hrem s hs) (by ring)))
        simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2] at hq
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hq]; ring
    exact (mul_eq_zero.mp (heq1.trans heq2.symm)).resolve_left ht.1.ne'
  have hd_icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, extDerivReal (Set.Icc 0 1) ψ₀ t = 0 := fun t ht ↦
    eq_zero_of_Ioo hrule.isAdmissibleShapePair.isC1OnReal_left.continuousOn_extDerivReal hd_oo ht
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht ↦ (hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1)
      hrule.isAdmissibleShapePair.isC1OnReal_left ht).congr_deriv (hd_icc t ht))
    (fun _ _ ↦ by rw [norm_zero]) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, hrule.isAdmissibleShapePair.left_one,
    hrule.isAdmissibleShapePair.left_zero] at hmvt
  norm_num at hmvt

end Papers.arxiv_2308_15201

