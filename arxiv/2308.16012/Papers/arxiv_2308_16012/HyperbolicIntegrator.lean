module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Munthe-Kaas, "Geometric integration on
   symmetric spaces", arXiv:2308.16012 (v1), https://arxiv.org/abs/2308.16012. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2308_16012.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Reflections, Hyperbolic Rodrigues Formula, and Canonical Hyperbolic Integrator (CHI)

This module formalizes the second half of Section 3.3 (`sec:hyperbolic`, Eqs. (30)–(36) and
Algorithm 6 `alg:hyperbolic_integration`) of Hans Munthe-Kaas, *Geometric integration on
symmetric spaces* (`arXiv:2308.16012v1`):

1. **Isometric reflections $\sigma_{\mathbf{s}}$, quadratic representation $Q_{\mathbf{s}}$, hat
   map $\hat{\mathbf{v}}$, triple bracket, and double adjoint** (Eqs. (30)–(31)):
   - $\sigma_{\mathbf{s}} = 2\mathbf{s}\langle \mathbf{s}, \_ \rangle - I$
     (`hyperbolicReflectionMatrix`), $Q_{\mathbf{s}} = \sigma_{\mathbf{s}} \sigma_o =
     \sigma_{\mathbf{s}} J$ (`hyperbolicQuadRepMatrix`), hat map
     $\hat{\mathbf{v}} = \mathbf{v}\langle o, \_ \rangle - o\langle \mathbf{v}, \_ \rangle$
     (`hyperbolicHat`),     triple bracket
     $[u, v, w] = [[\hat{u}, \hat{v}], \hat{w}] o = \langle u, w\rangle v - \langle v, w\rangle u$
     (`hyperbolicTripleBracket_eq_commutator_apply`, `hyperbolicTripleBracket_spatial_eq`),
     and $(\mathrm{ad}^2_v)^2 = \varphi^2 \mathrm{ad}^2_v$ (`hyperbolicAdSq_sq`).
2. **$\mathrm{dExp}_v^{-1}$, hyperbolic Rodrigues formula, geodesic exponential $\mathrm{Exp}_o$,
   parallel transport $\Gamma_\theta^{-1}$, and CHI (Algorithm 6)** (Eqs. (32)–(36),
   `alg:hyperbolic_integration`):
   - `hyperbolicOrthProj`, `hyperbolicDExpInv`, `hyperbolicHat_cube`,
     `hyperbolicRodriguesMatrix_eq_exp`, `hyperbolicExp`, `hyperbolicExp_mem_hyperbolic`,
     `hyperbolicParallelTransportInv`, `hyperbolicParallelTransportInv_mem_tangent`,
     `IsCHIStageSolution`, `chiStep`, and `chiStep_mem_hyperbolic`.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2308_16012

/-! ### Reflections, Hat Map, Triple Bracket, Rodrigues Formula & CHI -/

section HyperbolicIntegrator

/-- Isometric reflection matrix $\sigma_{\mathbf{s}} = 2 \mathbf{s} \langle \mathbf{s}, \_ \rangle
- I$ on Minkowski space (Eq. (30)). -/
noncomputable def hyperbolicReflectionMatrix {n : ℕ} (s : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (2 : ℝ) • Matrix.vecMulVec s.ofLp (lorentzJ n *ᵥ s.ofLp) - 1

theorem hyperbolicReflectionMatrix_mulVec {n : ℕ} (s z : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (hyperbolicReflectionMatrix s *ᵥ z.ofLp) =
      (2 * minkowskiInner s z) • s - z := by
  rw [minkowskiInner_comm s z]
  ext i
  simp [hyperbolicReflectionMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, minkowskiInner_apply, dotProduct, mul_comm, mul_left_comm]

/-- Quadratic representation matrix $Q_{\mathbf{s}} = \sigma_{\mathbf{s}} \sigma_o =
\sigma_{\mathbf{s}} J$ on $H^n$ (Eq. (31)). -/
noncomputable def hyperbolicQuadRepMatrix {n : ℕ} (s : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  hyperbolicReflectionMatrix s * lorentzJ n

/-- Explicit rank-one formula $Q_{\mathbf{s}} = 2 \mathbf{s}\mathbf{s}^T - J$ for the hyperbolic
quadratic representation (`CSI.tex` Eq. `eq:Hquad`, line 666). -/
theorem hyperbolicQuadRepMatrix_eq_two_vecMulVec_sub_J {n : ℕ}
    (s : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicQuadRepMatrix s = (2 : ℝ) • Matrix.vecMulVec s.ofLp s.ofLp - lorentzJ n := by
  ext i j
  have hJl : ∀ k : Fin (n + 1),
      (lorentzJ n *ᵥ s.ofLp) k = (if k = Fin.last n then 1 else -1) * s.ofLp k := by
    intro k
    simp [lorentzJ_def, Matrix.mulVec_diagonal]
  simp only [hyperbolicQuadRepMatrix, hyperbolicReflectionMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, lorentzJ_apply,
    smul_eq_mul, hJl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j <;> by_cases hj : j = Fin.last n
  · subst hij; subst hj; simp only [↓reduceIte]; ring
  · subst hij; simp only [hj, ↓reduceIte]; ring
  · subst hj; simp only [hij, ↓reduceIte]; ring
  · simp only [hij, hj, ↓reduceIte]; ring

/-- Verification of Eq. `eq:Hquad` (`CSI.tex` line 666): for $\mathbf{s} = (\underline{s}; s_0)
\in H^n$ with $s_0 = \sqrt{1 + \underline{s}^T \underline{s}}$,
$Q_{\mathbf{s}} = S_{\underline{s}}^2 = S_{2 s_0 \underline{s}}$. -/
theorem hyperbolicQuadRepMatrix_eq_boost_sq {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    let st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
    hyperbolicQuadRepMatrix (minkowskiAmbient (st, s)) =
      lorentzBoostMatrix s * lorentzBoostMatrix s ∧
    hyperbolicQuadRepMatrix (minkowskiAmbient (st, s)) =
      lorentzBoostMatrix ((2 * st) • s) := by
  intro st
  have h0 : (0 : ℝ) ≤ ⟪s, s⟫_ℝ := real_inner_self_nonneg
  have hst_sq : st ^ 2 = 1 + ⟪s, s⟫_ℝ := Real.sq_sqrt (by linarith)
  have hst_pos : 0 < st := Real.sqrt_pos.mpr (by linarith)
  have h2st_norm : Real.sqrt (1 + ⟪(2 * st) • s, (2 * st) • s⟫_ℝ) = 2 * st ^ 2 - 1 := by
    have h1 : 1 + ⟪(2 * st) • s, (2 * st) • s⟫_ℝ = (2 * st ^ 2 - 1) ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      nlinarith
    rw [h1, Real.sqrt_sq (by nlinarith)]
  have heq : hyperbolicQuadRepMatrix (minkowskiAmbient (st, s)) =
      lorentzBoostMatrix ((2 * st) • s) := by
    rw [hyperbolicQuadRepMatrix_eq_two_vecMulVec_sub_J]
    ext i j
    rw [lorentzBoostMatrix_apply]
    dsimp only
    rw [h2st_norm]
    have hl : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
      apply finSumFinEquiv.injective; simp
    have hc : ∀ k : Fin n, finSumFinEquiv.symm k.castSucc = Sum.inl k := by
      intro k; apply finSumFinEquiv.injective; simp
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [hl, Matrix.fromBlocks, Matrix.vecMulVec_apply, lorentzJ_apply, sq]
      · simp [hl, hc b, Matrix.fromBlocks, Matrix.vecMulVec_apply, lorentzJ_apply,
          (Fin.castSucc_ne_last b).symm]
        ring
    · refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [hl, hc a, Matrix.fromBlocks, Matrix.vecMulVec_apply, lorentzJ_apply,
          Fin.castSucc_ne_last a]
        ring
      · have hst2_ne : 2 * st ^ 2 - 1 + 1 ≠ 0 := by nlinarith
        by_cases hab : a = b
        · subst hab
          have hne : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
          simp only [hc a, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, lorentzJ_apply, Matrix.add_apply, Matrix.one_apply, hne,
            ↓reduceIte, minkowskiAmbient_castSucc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        · have hcs : a.castSucc ≠ b.castSucc := fun h ↦ hab (Fin.castSucc_inj.mp h)
          simp only [hc a, hc b, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.vecMulVec_apply, lorentzJ_apply, Matrix.add_apply, Matrix.one_apply, hab, hcs,
            ↓reduceIte, minkowskiAmbient_castSucc, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
  exact ⟨heq.trans (lorentzBoostMatrix_sq_eq s).symm, heq⟩

/-- Hyperbolic hat map $\hat{\mathbf{v}} = \mathbf{v} \langle o, \_ \rangle -
o \langle \mathbf{v}, \_ \rangle$ (`CSI.tex` line 673). -/
noncomputable def hyperbolicHat {n : ℕ} (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vecMulVec v.ofLp (lorentzJ n *ᵥ o.ofLp) -
    Matrix.vecMulVec o.ofLp (lorentzJ n *ᵥ v.ofLp)

theorem hyperbolicHat_mulVec {n : ℕ} (o v w : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (hyperbolicHat o v *ᵥ w.ofLp) =
      minkowskiInner o w • v - minkowskiInner v w • o := by
  rw [minkowskiInner_comm o w, minkowskiInner_comm v w]
  ext i
  simp [hyperbolicHat, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, minkowskiInner_apply, dotProduct,
    mul_comm]

theorem hyperbolicHat_apply_base {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0) :
    WithLp.toLp 2 (hyperbolicHat o v *ᵥ o.ofLp) = v := by
  rw [hyperbolicHat_mulVec, ho, hv, one_smul, zero_smul, sub_zero]

/-- Infinitesimal generator of the hyperbolic quadratic representation (`CSI.tex` Eq. `eq:xi`,
line 671): for $\gamma(0) = o \in H^n$ and $\gamma'(0) = \frac{1}{2} \mathbf{v}$
($\mathbf{v} \in T_o H^n$), $\left.\frac{d}{dt}\right|_{t=0} Q_{\gamma(t)}(\mathbf{y}) =
\hat{\mathbf{v}} \mathbf{y}$. -/
theorem isInfinitesimalGen_hyperbolic {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hγ0 : γ 0 = o)
    (hγ : HasDerivAt γ ((2 : ℝ)⁻¹ • v) 0) :
    IsInfinitesimalGen (fun x y ↦ hyperbolicSymMul x (hyperbolicSymMul o y)) γ v
      (fun y ↦ WithLp.toLp 2 (hyperbolicHat o v *ᵥ y.ofLp)) := by
  refine ⟨hγ, fun y ↦ ?_⟩
  let q := hyperbolicSymMul o y
  have hoq : minkowskiInner o q = minkowskiInner o y := by
    simp only [q, hyperbolicSymMul_def, minkowskiInner_sub_right, minkowskiInner_smul_right, ho]
    ring
  have hvq : minkowskiInner v q = -minkowskiInner v y := by
    simp only [q, hyperbolicSymMul_def, minkowskiInner_sub_right, minkowskiInner_smul_right, hv]
    ring
  let Jq : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (lorentzJ n *ᵥ q.ofLp)
  have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), minkowskiInner z q = ⟪z, Jq⟫_ℝ := by
    intro z
    rw [minkowskiInner_apply, PiLp.inner_apply, dotProduct]
    simp [Jq, mul_comm]
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * minkowskiInner (γ t) q)
      (2 * minkowskiInner ((2 : ℝ)⁻¹ • v) q) 0 := by
    simp_rw [hinner_eq]
    simpa using (hγ.inner ℝ (hasDerivAt_const (0 : ℝ) Jq)).const_mul 2
  have hprod := (hinner.smul hγ).sub (hasDerivAt_const (0 : ℝ) q)
  convert hprod using 1
  · ext t; rfl
  · dsimp only
    rw [hγ0, hyperbolicHat_mulVec, minkowskiInner_smul_left, hoq, hvq, sub_zero]
    module

/-- Remark (`CSI.tex` lines 675–680): for $v \in T_o H^n$ at $o = (\mathbf{0}; 1)$,
$\hat{v} \in d\alpha^- \cap d\beta^-$, i.e. $\hat{v}^T = \hat{v}$ ($d\alpha(\hat{v}) = -\hat{v}$)
and $J \hat{v} J = -\hat{v}$ ($d\beta(\hat{v}) = -\hat{v}$). -/
theorem hyperbolicHat_mem_antiFixed_dalpha_dbeta {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : minkowskiInner v (hyperbolicBasepoint n) = 0) :
    (hyperbolicHat (hyperbolicBasepoint n) v)ᵀ = hyperbolicHat (hyperbolicBasepoint n) v ∧
      lorentzJ n * hyperbolicHat (hyperbolicBasepoint n) v * lorentzJ n =
        -hyperbolicHat (hyperbolicBasepoint n) v := by
  have hv_last : v.ofLp (Fin.last n) = 0 := by
    have h := hv
    rw [minkowskiInner_eq_sum] at h
    simpa [hyperbolicBasepoint_ofLp, Fin.castSucc_ne_last] using h
  have hJo : lorentzJ n *ᵥ (hyperbolicBasepoint n).ofLp = (hyperbolicBasepoint n).ofLp := by
    ext i
    simp only [lorentzJ_def, Matrix.mulVec_diagonal, hyperbolicBasepoint_ofLp, Pi.single_apply]
    by_cases hi : i = Fin.last n <;> simp [hi]
  have hJv : lorentzJ n *ᵥ v.ofLp = -v.ofLp := by
    ext i
    simp only [lorentzJ_def, Matrix.mulVec_diagonal, Pi.neg_apply]
    by_cases hi : i = Fin.last n
    · subst hi; simp [hv_last]
    · simp [hi]
  have hhat_eq : hyperbolicHat (hyperbolicBasepoint n) v =
      Matrix.vecMulVec v.ofLp (hyperbolicBasepoint n).ofLp +
        Matrix.vecMulVec (hyperbolicBasepoint n).ofLp v.ofLp := by
    simp only [hyperbolicHat, hJo, hJv, Matrix.vecMulVec_neg, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · rw [hhat_eq]
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm, add_comm]
  · rw [hhat_eq]
    ext i j
    simp only [Matrix.mul_apply, lorentzJ_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.vecMulVec_apply, hyperbolicBasepoint_ofLp, Pi.single_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    · subst hi; subst hj; simp [hv_last]
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj]

/-- Triple bracket $[u, v, w] = [[\hat{u}, \hat{v}], \hat{w}] o = \langle u, w \rangle v -
\langle v, w \rangle u$ on $T_o H^n$ (Section 3.3). -/
noncomputable def hyperbolicTripleBracket {n : ℕ}
    (u v w : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  minkowskiInner u w • v - minkowskiInner v w • u

/-- Bundled trilinear map for `hyperbolicTripleBracket` on Minkowski space. -/
noncomputable def hyperbolicTripleBracketLinear (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) where
  toFun u :=
    { toFun v :=
        { toFun w := minkowskiInner u w • v - minkowskiInner v w • u
          map_add' w₁ w₂ := by simp only [minkowskiInner_add_right]; module
          map_smul' c w := by simp only [minkowskiInner_smul_right, RingHom.id_apply]; module }
      map_add' v₁ v₂ := by ext w i; simp [minkowskiInner_add_left]; ring
      map_smul' c v := by ext w i; simp [minkowskiInner_smul_left]; ring }
  map_add' u₁ u₂ := by ext v w i; simp [minkowskiInner_add_left]; ring
  map_smul' c u := by ext v w i; simp [minkowskiInner_smul_left]; ring

@[simp] theorem hyperbolicTripleBracketLinear_apply {n : ℕ}
    (u v w : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicTripleBracketLinear n u v w = hyperbolicTripleBracket u v w := rfl

/-- The hyperbolic triple bracket $[u, v, w] = \langle u, w \rangle v - \langle v, w \rangle u$
forms a Lie triple system (`CSI.tex` Section 3.3, Definition 2.5). -/
theorem isLieTripleSystem_hyperbolicTripleBracket (n : ℕ) :
    IsLieTripleSystem (hyperbolicTripleBracketLinear n) := by
  refine ⟨fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_⟩
  · simp [hyperbolicTripleBracket]
  · simp only [hyperbolicTripleBracketLinear_apply, hyperbolicTripleBracket,
      minkowskiInner_comm y x, minkowskiInner_comm z x, minkowskiInner_comm z y]
    module
  · simp only [hyperbolicTripleBracketLinear_apply, hyperbolicTripleBracket,
      minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_smul_left,
      minkowskiInner_smul_right]
    have hux : minkowskiInner x u = minkowskiInner u x := minkowskiInner_comm x u
    have huy : minkowskiInner y u = minkowskiInner u y := minkowskiInner_comm y u
    have hvx : minkowskiInner x v = minkowskiInner v x := minkowskiInner_comm x v
    have hvy : minkowskiInner y v = minkowskiInner v y := minkowskiInner_comm y v
    rw [hux, huy, hvx, hvy]
    module

/-- Verification that $[[\hat{u}, \hat{v}], \hat{w}] o = \langle u, w \rangle v -
\langle v, w \rangle u$ for $o \in H^n$ and $u, v, w \in T_o H^n$ (Section 3.3). -/
theorem hyperbolicTripleBracket_eq_commutator_apply {n : ℕ}
    {o u v w : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hu : minkowskiInner u o = 0)
    (hv : minkowskiInner v o = 0) (hw : minkowskiInner w o = 0) :
    WithLp.toLp 2 ((⁅⁅hyperbolicHat o u, hyperbolicHat o v⁆, hyperbolicHat o w⁆) *ᵥ o.ofLp) =
      hyperbolicTripleBracket u v w := by
  have hvec : ∀ a z : EuclideanSpace ℝ (Fin (n + 1)),
      hyperbolicHat o a *ᵥ z.ofLp = minkowskiInner o z • a.ofLp - minkowskiInner a z • o.ofLp := by
    intro a z
    exact congrArg WithLp.ofLp (hyperbolicHat_mulVec o a z)
  have hou : minkowskiInner o u = 0 := by rw [minkowskiInner_comm]; exact hu
  have hov : minkowskiInner o v = 0 := by rw [minkowskiInner_comm]; exact hv
  have how : minkowskiInner o w = 0 := by rw [minkowskiInner_comm]; exact hw
  ext i
  rw [Ring.lie_def, Ring.lie_def]
  simp only [sub_mul, mul_sub, mul_assoc, Matrix.sub_mulVec, Pi.sub_apply]
  simp only [← Matrix.mulVec_mulVec, hvec, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]
  simp only [ho, hu, hv, hw, hou, hov, how, minkowskiInner_sub_right, minkowskiInner_smul_right,
    minkowskiInner_comm v u, minkowskiInner_comm w u, minkowskiInner_comm w v,
    hyperbolicTripleBracket, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
    WithLp.ofLp_smul]
  ring

/-- Spatial coordinate expression for the triple bracket on $T_o H^n \simeq \mathbb{R}^n \times
\{0\}$ (`CSI.tex` line 684): for $\mathbf{u} = (u; 0)$, $\mathbf{v} = (v; 0)$,
$\mathbf{w} = (w; 0)$ with $u, v, w \in \mathbb{R}^n$, since $\langle \mathbf{v}, \mathbf{w}
\rangle = -v^T w$, we have
$[\mathbf{u}, \mathbf{v}, \mathbf{w}] = ((v^T w I - v w^T) u;\, 0)$. -/
theorem hyperbolicTripleBracket_spatial_eq {n : ℕ}
    (u v w : EuclideanSpace ℝ (Fin n)) :
    hyperbolicTripleBracket (minkowskiAmbient (0, u)) (minkowskiAmbient (0, v))
      (minkowskiAmbient (0, w)) =
      minkowskiAmbient (0, ⟪v, w⟫_ℝ • u - ⟪w, u⟫_ℝ • v) := by
  have hinner : ∀ a b : EuclideanSpace ℝ (Fin n),
      minkowskiInner (minkowskiAmbient (0, a)) (minkowskiAmbient (0, b)) = -⟪a, b⟫_ℝ := by
    intro a b
    rw [minkowskiInner_eq_sum, PiLp.inner_apply]
    simp [mul_comm]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [hyperbolicTripleBracket]
  · intro k
    simp only [hyperbolicTripleBracket, minkowskiAmbient_castSucc, hinner, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, real_inner_comm u w]
    ring

/-- Double adjoint operator $\mathrm{ad}^2_v w = [w, v, v] = \langle v, w \rangle v -
\langle v, v \rangle w$ on $T_o H^n$ (Section 3.3). -/
noncomputable def hyperbolicAdSq {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun w := minkowskiInner v w • v - minkowskiInner v v • w
  map_add' w₁ w₂ := by
    simp only [minkowskiInner_add_right]
    module
  map_smul' c w := by
    simp only [minkowskiInner_smul_right, RingHom.id_apply]
    module

/-- $(\mathrm{ad}^2_v)^2 = \varphi^2 \mathrm{ad}^2_v$ where $\varphi^2 = -\langle v, v \rangle$
(Section 3.3). -/
theorem hyperbolicAdSq_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicAdSq v ∘ₗ hyperbolicAdSq v = (-minkowskiInner v v) • hyperbolicAdSq v := by
  ext w i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hyperbolicAdSq, LinearMap.coe_mk,
    AddHom.coe_mk, minkowskiInner_sub_right, minkowskiInner_smul_right,
    WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Minkowski projection $\pi_v^\perp w = w - \frac{\langle v, w \rangle}{\langle v, v \rangle} v$
(Eq. (33)). -/
noncomputable def hyperbolicOrthProj {n : ℕ} (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  w - (minkowskiInner v w / minkowskiInner v v) • v

/-- Inverse differential of the exponential map on $H^n$ (Eq. (32)):
$\mathrm{dExp}_v^{-1} w = w + \left(\frac{\varphi}{\sinh \varphi} - 1\right) \pi_v^\perp w$
where $\varphi = \sqrt{-\langle v, v \rangle}$. -/
noncomputable def hyperbolicDExpInv {n : ℕ} (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := Real.sqrt (-minkowskiInner v v)
  if φ = 0 then w
  else w + (φ / Real.sinh φ - 1) • hyperbolicOrthProj v w

/-- Forward differential $\mathrm{dExp}_v w = w + (\frac{\sinh \varphi}{\varphi} - 1) \pi_v^\perp w$
on $H^n$ where $\varphi = \sqrt{-\langle v, v \rangle}$ (Section 3.3, Proposition 2.1). -/
noncomputable def hyperbolicDExp {n : ℕ} (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := Real.sqrt (-minkowskiInner v v)
  if φ = 0 then w
  else w + (Real.sinh φ / φ - 1) • hyperbolicOrthProj v w

theorem hyperbolicOrthProj_idem {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hvv : minkowskiInner v v ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicOrthProj v (hyperbolicOrthProj v w) = hyperbolicOrthProj v w := by
  simp only [hyperbolicOrthProj, minkowskiInner_sub_right, minkowskiInner_smul_right]
  have hcancel :
      (minkowskiInner v w - minkowskiInner v w / minkowskiInner v v * minkowskiInner v v) /
        minkowskiInner v v = 0 := by
    rw [div_mul_cancel₀ _ hvv, sub_self, zero_div]
  rw [hcancel, zero_smul, sub_zero]

/-- Unconditional exact inversion $\mathrm{dExp}_v^{-1}(\mathrm{dExp}_v w) = w$ and
$\mathrm{dExp}_v(\mathrm{dExp}_v^{-1} w) = w$ for all spacelike vectors $\langle v, v \rangle \le 0$
(hence for all $v \in T_o H^n$, `CSI.tex` Eq. `eq:Hdexpinv`). -/
theorem hyperbolicDExpInv_hyperbolicDExp {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv_sp : minkowskiInner v v ≤ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicDExpInv v (hyperbolicDExp v w) = w ∧
      hyperbolicDExp v (hyperbolicDExpInv v w) = w := by
  set φ := Real.sqrt (-minkowskiInner v v)
  by_cases hφ : φ = 0
  · simp [hyperbolicDExp, hyperbolicDExpInv, φ, hφ]
  · have hφ_pos : 0 < φ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hφ)
    have hsinh_ne : Real.sinh φ ≠ 0 := (Real.sinh_pos_iff.mpr hφ_pos).ne'
    have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
    have hvv_ne : minkowskiInner v v ≠ 0 := by
      intro h0; rw [h0, neg_zero] at hφ_sq; exact hφ (by nlinarith)
    have hproj_add : ∀ (c : ℝ) (u z : EuclideanSpace ℝ (Fin (n + 1))),
        hyperbolicOrthProj v (u + c • hyperbolicOrthProj v z) =
          hyperbolicOrthProj v u + c • hyperbolicOrthProj v z := by
      intro c u z
      have hlin : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
          hyperbolicOrthProj v (a + c • b) = hyperbolicOrthProj v a + c • hyperbolicOrthProj v b :=
        fun a b ↦ by
          simp only [hyperbolicOrthProj, minkowskiInner_add_right, minkowskiInner_smul_right,
            add_div]
          module
      rw [hlin, hyperbolicOrthProj_idem hvv_ne]
    simp only [hyperbolicDExp, hyperbolicDExpInv, φ, hφ, ↓reduceIte]
    rw [hproj_add, hproj_add, smul_add, smul_add, smul_smul, smul_smul]
    have hc1 : (Real.sinh φ / φ - 1) +
        ((φ / Real.sinh φ - 1) + (φ / Real.sinh φ - 1) * (Real.sinh φ / φ - 1)) = 0 := by
      field_simp; ring
    have hc2 : (φ / Real.sinh φ - 1) +
        ((Real.sinh φ / φ - 1) + (Real.sinh φ / φ - 1) * (φ / Real.sinh φ - 1)) = 0 := by
      field_simp; ring
    refine ⟨?_, ?_⟩
    · calc (w + (Real.sinh φ / φ - 1) • hyperbolicOrthProj v w) +
            ((φ / Real.sinh φ - 1) • hyperbolicOrthProj v w +
              ((φ / Real.sinh φ - 1) * (Real.sinh φ / φ - 1)) • hyperbolicOrthProj v w)
          = w + ((Real.sinh φ / φ - 1) +
              ((φ / Real.sinh φ - 1) +
                (φ / Real.sinh φ - 1) * (Real.sinh φ / φ - 1))) • hyperbolicOrthProj v w := by
            module
        _ = w := by rw [hc1, zero_smul, add_zero]
    · calc (w + (φ / Real.sinh φ - 1) • hyperbolicOrthProj v w) +
            ((Real.sinh φ / φ - 1) • hyperbolicOrthProj v w +
              ((Real.sinh φ / φ - 1) * (φ / Real.sinh φ - 1)) • hyperbolicOrthProj v w)
          = w + ((φ / Real.sinh φ - 1) +
              ((Real.sinh φ / φ - 1) +
                (Real.sinh φ / φ - 1) * (φ / Real.sinh φ - 1))) • hyperbolicOrthProj v w := by
            module
        _ = w := by rw [hc2, zero_smul, add_zero]

/-- Cube identity $\hat{v}^3 = \varphi^2 \hat{v}$ with $\varphi^2 = -\langle v, v \rangle$
for $o \in H^n$ and $v \in T_o H^n$ (`CSI.tex` line 697). -/
theorem hyperbolicHat_cube {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0) :
    hyperbolicHat o v ^ 3 = (-minkowskiInner v v) • hyperbolicHat o v := by
  have hov : minkowskiInner o v = 0 := by rw [minkowskiInner_comm]; exact hv
  ext i j
  let e : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col j)
  have hpow3 : hyperbolicHat o v ^ 3 =
      hyperbolicHat o v * (hyperbolicHat o v * hyperbolicHat o v) := pow_three _
  have hmul : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      WithLp.toLp 2 ((A * B) *ᵥ z.ofLp) =
        WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ z.ofLp)).ofLp) := by
    intro A B z
    ext k
    simp [Matrix.mulVec_mulVec]
  have hcol : WithLp.toLp 2 ((hyperbolicHat o v ^ 3) *ᵥ e.ofLp) =
      WithLp.toLp 2 (((-minkowskiInner v v) • hyperbolicHat o v) *ᵥ e.ofLp) := by
    rw [hpow3, hmul, hmul, hyperbolicHat_mulVec, hyperbolicHat_mulVec, hyperbolicHat_mulVec]
    simp only [Matrix.smul_mulVec, WithLp.toLp_smul, hyperbolicHat_mulVec,
      minkowskiInner_sub_right, minkowskiInner_smul_right, ho, hv, hov]
    module
  have hcol_i := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) hcol
  simpa [e, Matrix.mulVec, dotProduct, Matrix.one_apply] using hcol_i

private lemma inner_spatialPart_sq_le {n : ℕ} (v o : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪spatialPart v, spatialPart o⟫_ℝ ^ 2 ≤
      ‖spatialPart v‖ ^ 2 * ‖spatialPart o‖ ^ 2 := by
  calc ⟪spatialPart v, spatialPart o⟫_ℝ ^ 2
      = |⟪spatialPart v, spatialPart o⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖spatialPart v‖ * ‖spatialPart o‖) ^ 2 := by
      have := abs_real_inner_le_norm (spatialPart v) (spatialPart o)
      gcongr
    _ = ‖spatialPart v‖ ^ 2 * ‖spatialPart o‖ ^ 2 := by ring

private lemma eq_zero_of_minkowskiInner_self_eq_zero {n : ℕ}
    {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0)
    (hvv0 : minkowskiInner v v = 0) : v = 0 := by
  have ho_inner := ho
  rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at ho_inner
  rw [minkowskiInner_eq_time_sub_spatial] at hv
  rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at hvv0
  simp only [← sq] at ho_inner hvv0
  have hcs_sq := inner_spatialPart_sq_le v o
  set vt := v.ofLp (Fin.last n)
  set ot := o.ofLp (Fin.last n)
  have hv_sq : (vt * ot) ^ 2 = ⟪spatialPart v, spatialPart o⟫_ℝ ^ 2 := by
    linear_combination (vt * ot + ⟪spatialPart v, spatialPart o⟫_ℝ) * hv
  have hvt0 : vt = 0 := by
    nlinarith [sq_nonneg vt, sq_nonneg ‖spatialPart v‖, sq_nonneg ‖spatialPart o‖, hv_sq]
  have hsp0 : spatialPart v = 0 := by
    have hn0 : ‖spatialPart v‖ = 0 := by nlinarith [sq_nonneg ‖spatialPart v‖]
    exact norm_eq_zero.mp hn0
  ext k
  refine Fin.lastCases hvt0 ?_ k
  intro a
  exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp a) hsp0

/-- Hyperbolic Rodrigues matrix formula on $H^n$ (Eq. (34)):
$\exp(\hat{v}) = I + \frac{\sinh \varphi}{\varphi} \hat{v} +
\frac{\cosh \varphi - 1}{\varphi^2} \hat{v}^2$ where $\varphi = \sqrt{-\langle v, v \rangle}$. -/
noncomputable def hyperbolicRodriguesMatrix {n : ℕ} (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let φ := Real.sqrt (-minkowskiInner v v)
  if φ = 0 then 1
  else 1 + (Real.sinh φ / φ) • hyperbolicHat o v +
    ((Real.cosh φ - 1) / φ ^ 2) • hyperbolicHat o v ^ 2

/-- Half-angle form of the hyperbolic Rodrigues formula (`CSI.tex` line 698):
$I + \frac{\sinh \varphi}{\varphi} \hat{v} + \frac{1}{2}\frac{\sinh^2(\varphi/2)}{(\varphi/2)^2}
\hat{v}^2$. -/
theorem hyperbolicRodriguesMatrix_eq_halfAngle {n : ℕ}
    (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicRodriguesMatrix o v =
      let φ := Real.sqrt (-minkowskiInner v v)
      if φ = 0 then 1
      else 1 + (Real.sinh φ / φ) • hyperbolicHat o v +
        ((2 : ℝ)⁻¹ * (Real.sinh (φ / 2) / (φ / 2)) ^ 2) • hyperbolicHat o v ^ 2 := by
  dsimp only [hyperbolicRodriguesMatrix]
  split_ifs with hφ
  · rfl
  · congr 2
    set φ := Real.sqrt (-minkowskiInner v v)
    have hcosh : Real.cosh φ = 1 + 2 * Real.sinh (φ / 2) ^ 2 := by
      have h1 := Real.cosh_two_mul (φ / 2)
      have h2 := Real.cosh_sq_sub_sinh_sq (φ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h1
      linarith
    rw [hcosh]
    field_simp
    ring

/-- Proof of the hyperbolic Rodrigues formula $\exp(\hat{v}) = I + \frac{\sinh \varphi}{\varphi}
\hat{v} + \frac{\cosh \varphi - 1}{\varphi^2} \hat{v}^2$ for $o \in H^n$ and
$v \in T_o H^n$ (Eq. (34)). -/
theorem hyperbolicRodriguesMatrix_eq_exp {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0)
    (hv_spacelike : minkowskiInner v v ≤ 0) :
    NormedSpace.exp (hyperbolicHat o v) = hyperbolicRodriguesMatrix o v := by
  set φ := Real.sqrt (-minkowskiInner v v)
  have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
  have hcube : hyperbolicHat o v ^ 3 = (φ ^ 2) • hyperbolicHat o v := by
    rw [hyperbolicHat_cube ho hv, hφ_sq]
  by_cases hφ : φ = 0
  · have h3_zero : hyperbolicHat o v ^ 3 = 0 := by simp [hcube, hφ]
    have h4_zero : hyperbolicHat o v ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by omega, pow_succ, h3_zero, zero_mul]
    ext i j
    have hser := Matrix.exp_series_hasSum_exp_apply (hyperbolicHat o v) i j
    simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] at hser
    have hfin : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (hyperbolicHat o v ^ k) i j)
        (∑ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹) * (hyperbolicHat o v ^ k) i j) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm, pow_add, h3_zero, mul_zero]
      simp
    have heq := hser.unique hfin
    have hv0 : v = 0 := by
      have hvv0 : minkowskiInner v v = 0 := by
        rw [hφ, zero_pow two_ne_zero] at hφ_sq
        linarith
      exact eq_zero_of_minkowskiInner_self_eq_zero ho hv hvv0
    subst hv0
    have h0_mat : hyperbolicHat o 0 = 0 := by ext a b; simp [hyperbolicHat]
    have h1_zero : (hyperbolicHat o 0) i j = 0 := by simp [h0_mat]
    have h2_zero : (hyperbolicHat o 0 ^ 2) i j = 0 := by simp [h0_mat]
    simp only [hyperbolicRodriguesMatrix, φ, hφ, ↓reduceIte]
    rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h1_zero, h2_zero]
  · have hpow_odd : ∀ m : ℕ, hyperbolicHat o v ^ (2 * m + 1) =
        (φ ^ (2 * m)) • hyperbolicHat o v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        have h3 : hyperbolicHat o v * hyperbolicHat o v * hyperbolicHat o v =
            hyperbolicHat o v ^ 3 := by
          rw [pow_three, mul_assoc]
        rw [hexp, pow_add, ihm, Algebra.smul_mul_assoc, sq, ← mul_assoc, h3, hcube, smul_smul]
        congr 1
        ring
    have hpow_even : ∀ m : ℕ, hyperbolicHat o v ^ (2 * m + 2) =
        (φ ^ (2 * m)) • hyperbolicHat o v ^ 2 := by
      intro m
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, hpow_odd, Algebra.smul_mul_assoc,
        sq]
    ext i j
    have hser := Matrix.exp_series_hasSum_exp_apply (hyperbolicHat o v) i j
    simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] at hser
    have hsinh := ((Real.hasSum_sinh φ).div_const φ).mul_right ((hyperbolicHat o v) i j)
    have hcosh_sub : HasSum (fun m : ℕ ↦
        φ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) (Real.cosh φ - 1) := by
      have hcosh0 : HasSum (fun n : ℕ ↦ φ ^ (2 * n) / ((2 * n).factorial : ℝ))
          ((Real.cosh φ - 1) +
            ∑ k ∈ Finset.range 1, φ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        simpa using Real.hasSum_cosh φ
      have hshift := (hasSum_nat_add_iff 1).mpr hcosh0
      convert hshift using 1
    have hcosh_term := (hcosh_sub.div_const (φ ^ 2)).mul_right ((hyperbolicHat o v ^ 2) i j)
    let g : ℕ → ℝ := fun k ↦ ((k.factorial : ℝ)⁻¹) * (hyperbolicHat o v ^ k) i j
    have hg0 : g 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by simp [g]
    have hg_odd : ∀ m : ℕ, g (2 * m + 1) =
        (φ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) / φ) * (hyperbolicHat o v) i j := by
      intro m
      simp only [g, hpow_odd, Matrix.smul_apply, smul_eq_mul]
      have hpow_split : φ ^ (2 * m + 1) = φ ^ (2 * m) * φ := pow_succ _ _
      rw [hpow_split]
      field_simp
    have hg_even : ∀ m : ℕ, g (2 * m + 2) =
        (φ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) / φ ^ 2) *
          (hyperbolicHat o v ^ 2) i j := by
      intro m
      simp only [g, hpow_even, Matrix.smul_apply, smul_eq_mul]
      have hpow_split : φ ^ (2 * m + 2) = φ ^ (2 * m) * φ ^ 2 := pow_add _ _ _
      rw [hpow_split]
      field_simp
    have hser' : HasSum g ((NormedSpace.exp (hyperbolicHat o v) i j - g 0) +
        ∑ k ∈ Finset.range 1, g k) := by
      simpa [g] using hser
    have htail : HasSum (fun k : ℕ ↦ g (k + 1))
        (NormedSpace.exp (hyperbolicHat o v) i j - g 0) :=
      (hasSum_nat_add_iff 1).mpr hser'
    have htail_split : HasSum (fun k : ℕ ↦ g (k + 1))
        ((Real.sinh φ / φ) * (hyperbolicHat o v) i j +
          ((Real.cosh φ - 1) / φ ^ 2) * (hyperbolicHat o v ^ 2) i j) := by
      have hev : HasSum (fun m : ℕ ↦ g ((2 * m) + 1))
          ((Real.sinh φ / φ) * (hyperbolicHat o v) i j) := by
        convert hsinh using 1
        ext m
        exact hg_odd m
      have hodd : HasSum (fun m : ℕ ↦ g ((2 * m + 1) + 1))
          (((Real.cosh φ - 1) / φ ^ 2) * (hyperbolicHat o v ^ 2) i j) := by
        convert hcosh_term using 1
        ext m
        rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega]
        exact hg_even m
      exact hev.even_add_odd hodd
    have hdiff_eq := htail.unique htail_split
    simp only [hyperbolicRodriguesMatrix, φ, hφ, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linarith [hg0]

/-- Geodesic exponential $\mathrm{Exp}_o(v) = \frac{\sinh \varphi}{\varphi} v + \cosh(\varphi) o$
on $H^n$ where $\varphi = \sqrt{-\langle v, v \rangle}$ (Eq. (35)). -/
noncomputable def hyperbolicExp {n : ℕ} (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := Real.sqrt (-minkowskiInner v v)
  if φ = 0 then o
  else (Real.sinh φ / φ) • v + Real.cosh φ • o

@[simp] theorem hyperbolicExp_zero {n : ℕ} (o : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicExp o 0 = o := by
  simp [hyperbolicExp]

/-- Verification that $\exp(\hat{v}) o = \mathrm{Exp}_o(v)$ for $o \in H^n$ and $v \in T_o H^n$
(Eq. (35)). -/
theorem hyperbolicRodriguesMatrix_mulVec_base {n : ℕ}
    {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1) (hv : minkowskiInner v o = 0)
    (hv_spacelike : minkowskiInner v v ≤ 0) :
    WithLp.toLp 2 (hyperbolicRodriguesMatrix o v *ᵥ o.ofLp) = hyperbolicExp o v := by
  set φ := Real.sqrt (-minkowskiInner v v)
  have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
  by_cases hφ : φ = 0
  · ext i
    simp [hyperbolicRodriguesMatrix, hyperbolicExp, φ, hφ]
  · have hov : minkowskiInner o v = 0 := by rw [minkowskiInner_comm]; exact hv
    have hv1 : WithLp.toLp 2 (hyperbolicHat o v *ᵥ o.ofLp) = v :=
      hyperbolicHat_apply_base ho hv
    have hv2 : WithLp.toLp 2 ((hyperbolicHat o v ^ 2) *ᵥ o.ofLp) = (φ ^ 2) • o := by
      rw [sq]
      ext i
      change ((hyperbolicHat o v * hyperbolicHat o v) *ᵥ o.ofLp) i = ((φ ^ 2) • o).ofLp i
      have hmul : ((hyperbolicHat o v * hyperbolicHat o v) *ᵥ o.ofLp) i =
          (hyperbolicHat o v *ᵥ (WithLp.toLp 2 (hyperbolicHat o v *ᵥ o.ofLp)).ofLp) i := by
        simp [Matrix.mulVec_mulVec]
      rw [hmul, hv1]
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i)
        (hyperbolicHat_mulVec o v v)
      simpa [hov, hφ_sq] using h2
    ext i
    simp only [hyperbolicRodriguesMatrix, hyperbolicExp, φ, hφ, ↓reduceIte, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_add, WithLp.ofLp_smul]
    have h1_i := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) hv1
    have h2_i := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) hv2
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1_i h2_i
    rw [h1_i, h2_i]
    have hcancel : (Real.cosh φ - 1) / φ ^ 2 * (φ ^ 2 * o.ofLp i) =
        (Real.cosh φ - 1) * o.ofLp i := by
      field_simp
    rw [hcancel]
    ring

/-- Every tangent vector $v \in T_o H^n$ ($\langle v, o \rangle = 0$ with $o \in H^n$) is
spacelike ($\langle v, v \rangle \le 0$). -/
theorem minkowskiInner_self_nonpos_of_tangent {n : ℕ}
    {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    (hv : minkowskiInner v o = 0) :
    minkowskiInner v v ≤ 0 := by
  have ho0 := ho.1
  rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at ho0
  rw [minkowskiInner_eq_time_sub_spatial] at hv
  rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq]
  simp only [← sq] at ho0 ⊢
  have hcs_sq := inner_spatialPart_sq_le v o
  set vt := v.ofLp (Fin.last n)
  set ot := o.ofLp (Fin.last n)
  have hv_sq : (vt * ot) ^ 2 = ⟪spatialPart v, spatialPart o⟫_ℝ ^ 2 := by
    linear_combination (vt * ot + ⟪spatialPart v, spatialPart o⟫_ℝ) * hv
  nlinarith [sq_nonneg vt, sq_nonneg ‖spatialPart v‖, sq_nonneg ‖spatialPart o‖, hv_sq]

/-- The geodesic exponential $\mathrm{Exp}_o(v)$ lies on $H^n$ whenever $o \in H^n$ and
$v \in T_o H^n$ ($\langle v, o \rangle = 0$) (Section 3.3). -/
theorem hyperbolicExp_mem_hyperbolic {n : ℕ}
    {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    (hv : minkowskiInner v o = 0) :
    minkowskiInner (hyperbolicExp o v) (hyperbolicExp o v) = 1 ∧
      0 < (hyperbolicExp o v).ofLp (Fin.last n) := by
  have hv_sp := minkowskiInner_self_nonpos_of_tangent ho hv
  set φ := Real.sqrt (-minkowskiInner v v)
  have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
  by_cases hφ : φ = 0
  · simpa [hyperbolicExp, φ, hφ] using ho
  · have hov : minkowskiInner o v = 0 := by rw [minkowskiInner_comm]; exact hv
    refine ⟨?_, ?_⟩
    · simp only [hyperbolicExp, φ, hφ, ↓reduceIte, minkowskiInner_add_left,
        minkowskiInner_add_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
        ho.1, hv, hov]
      have hvv : minkowskiInner v v = -φ ^ 2 := by linarith
      have hsinh2 : (Real.sinh φ / φ) * ((Real.sinh φ / φ) * (-φ ^ 2)) = -Real.sinh φ ^ 2 := by
        field_simp
      calc (Real.sinh φ / φ) * ((Real.sinh φ / φ) * minkowskiInner v v + Real.cosh φ * 0) +
            Real.cosh φ * ((Real.sinh φ / φ) * 0 + Real.cosh φ * 1)
          = (Real.sinh φ / φ) * ((Real.sinh φ / φ) * (-φ ^ 2)) + Real.cosh φ ^ 2 := by
            linear_combination ((Real.sinh φ / φ) ^ 2) * hvv
        _ = Real.cosh φ ^ 2 - Real.sinh φ ^ 2 := by rw [hsinh2]; ring
        _ = 1 := Real.cosh_sq_sub_sinh_sq φ
    · simp only [hyperbolicExp, φ, hφ, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ho0 := ho.1
      rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at ho0
      rw [minkowskiInner_eq_time_sub_spatial] at hv
      simp only [← sq] at ho0
      have hcs_sq := inner_spatialPart_sq_le v o
      have hv_norm : ‖spatialPart v‖ ^ 2 = v.ofLp (Fin.last n) ^ 2 + φ ^ 2 := by
        have hvv := hφ_sq
        rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at hvv
        linarith
      set vt := v.ofLp (Fin.last n)
      set ot := o.ofLp (Fin.last n)
      have hv_sq : (vt * ot) ^ 2 = ⟪spatialPart v, spatialPart o⟫_ℝ ^ 2 := by
        linear_combination (vt * ot + ⟪spatialPart v, spatialPart o⟫_ℝ) * hv
      have hcosh_pos : 0 < Real.cosh φ := Real.cosh_pos φ
      have hsinh_nonneg : 0 ≤ Real.sinh φ := Real.sinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
      have hφ_pos : 0 < φ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hφ)
      have hgap : (Real.sinh φ / φ * vt) ^ 2 < (Real.cosh φ * ot) ^ 2 := by
        have hcosh_sq := Real.cosh_sq φ
        have h1 : (Real.sinh φ / φ) ^ 2 * φ ^ 2 = Real.sinh φ ^ 2 := by field_simp
        have h2 : vt ^ 2 ≤ φ ^ 2 * (ot ^ 2 - 1) := by
          nlinarith [sq_nonneg vt, sq_nonneg φ, sq_nonneg ‖spatialPart o‖, hv_sq]
        have h3 : (Real.sinh φ / φ * vt) ^ 2 ≤ Real.sinh φ ^ 2 * (ot ^ 2 - 1) := by
          calc (Real.sinh φ / φ * vt) ^ 2
              = (Real.sinh φ / φ) ^ 2 * vt ^ 2 := by ring
            _ ≤ (Real.sinh φ / φ) ^ 2 * (φ ^ 2 * (ot ^ 2 - 1)) := by gcongr
            _ = Real.sinh φ ^ 2 * (ot ^ 2 - 1) := by linear_combination (ot ^ 2 - 1) * h1
        nlinarith [sq_nonneg (Real.sinh φ), sq_nonneg ot, ho.2]
      have habs : |Real.sinh φ / φ * vt| < |Real.cosh φ * ot| := sq_lt_sq.mp hgap
      rw [abs_of_pos (mul_pos hcosh_pos ho.2)] at habs
      have hlt : -(Real.sinh φ / φ * vt) < Real.cosh φ * ot :=
        lt_of_le_of_lt (neg_le_abs _) habs
      linarith

/-- Tangent space $T_o H^n = \{\mathbf{w} \in \mathbb{R}^{n+1} \mid \langle \mathbf{w}, o
\rangle = 0\}$ at $o \in H^n$ (`CSI.tex` line 707). -/
noncomputable def hyperbolicTangentAt {n : ℕ} (o : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {w | minkowskiInner w o = 0}
  zero_mem' := minkowskiInner_zero_left o
  add_mem' {u v} hu hv := by
    change minkowskiInner (u + v) o = 0
    rw [minkowskiInner_add_left, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change minkowskiInner (c • v) o = 0
    rw [minkowskiInner_smul_left, hv, mul_zero]

/-- Scaled hyperbolic geodesic exponential formula: for $o \in H^n$ and $v \in T_o H^n$,
$\mathrm{Exp}_o(t v) = \frac{\sinh(t \varphi)}{\varphi} v + \cosh(t \varphi) o$ for all
$t \in \mathbb{R}$, where $\varphi = \sqrt{-\langle v, v \rangle}$ (with the first term $0$ when
$\varphi = 0$). -/
theorem hyperbolicExp_smul_eq {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    (hv : minkowskiInner v o = 0) (t : ℝ) :
    hyperbolicExp o (t • v) =
      (let φ := Real.sqrt (-minkowskiInner v v)
       if φ = 0 then 0 else Real.sinh (t * φ) / φ) • v +
        Real.cosh (t * Real.sqrt (-minkowskiInner v v)) • o := by
  have hv_sp := minkowskiInner_self_nonpos_of_tangent ho hv
  set φ := Real.sqrt (-minkowskiInner v v)
  have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
  have hinner_t : Real.sqrt (-minkowskiInner (t • v) (t • v)) = |t| * φ := by
    have h1 : -minkowskiInner (t • v) (t • v) = (|t| * φ) ^ 2 := by
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
      calc -(t * (t * minkowskiInner v v)) = t ^ 2 * (-minkowskiInner v v) := by ring
        _ = |t| ^ 2 * φ ^ 2 := by rw [sq_abs, hφ_sq]
        _ = (|t| * φ) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))]
  dsimp only [hyperbolicExp]
  rw [hinner_t]
  by_cases hφ : φ = 0
  · simp [hφ]
  · by_cases ht : t = 0
    · subst ht; simp [hφ]
    · have hne : |t| * φ ≠ 0 := mul_ne_zero (abs_ne_zero.mpr ht) hφ
      simp only [hne, hφ, ↓reduceIte, smul_smul]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · rw [abs_of_neg hlt, neg_mul, Real.sinh_neg, Real.cosh_neg]
        have hc : -Real.sinh (t * φ) / -(t * φ) * t = Real.sinh (t * φ) / φ := by field_simp
        rw [hc]
      · exact (ht rfl).elim
      · rw [abs_of_pos hgt]
        have hc : (Real.sinh (t * φ) / (t * φ)) * t = Real.sinh (t * φ) / φ := by field_simp
        rw [hc]

/-- Initial velocity of the hyperbolic geodesic ray:
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}_o(t v) = v$ for $o \in H^n$ and $v \in T_o H^n$
(Proposition 2.3). -/
theorem hasDerivAt_hyperbolicExp_smul {n : ℕ} {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    (hv : minkowskiInner v o = 0) :
    HasDerivAt (fun t : ℝ ↦ hyperbolicExp o (t • v)) v 0 := by
  have hv_sp := minkowskiInner_self_nonpos_of_tangent ho hv
  set φ := Real.sqrt (-minkowskiInner v v)
  have hφ_sq : φ ^ 2 = -minkowskiInner v v := Real.sq_sqrt (by linarith)
  have hfn : (fun t : ℝ ↦ hyperbolicExp o (t • v)) =
      fun t : ℝ ↦
        (if φ = 0 then 0 else Real.sinh (t * φ) / φ) • v + Real.cosh (t * φ) • o :=
    funext (hyperbolicExp_smul_eq ho hv)
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ t * φ) φ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const φ
  have hsinh : HasDerivAt (fun t : ℝ ↦ Real.sinh (t * φ)) φ 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (0 * φ)).comp (0 : ℝ) hlin
  have hcosh : HasDerivAt (fun t : ℝ ↦ Real.cosh (t * φ)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (0 * φ)).comp (0 : ℝ) hlin
  have hcoeff : HasDerivAt (fun t : ℝ ↦ if φ = 0 then (0 : ℝ) else Real.sinh (t * φ) / φ)
      (if φ = 0 then 0 else φ / φ) 0 := by
    by_cases hφ0 : φ = 0
    · simp only [hφ0, ↓reduceIte]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simp only [hφ0, ↓reduceIte]; exact hsinh.div_const φ
  have htot := (hcoeff.smul_const v).add (hcosh.smul_const o)
  convert htot using 1
  by_cases hφ0 : φ = 0
  · have hvv0 : minkowskiInner v v = 0 := by
      rw [hφ0, zero_pow two_ne_zero] at hφ_sq
      linarith
    have hv0 : v = 0 := eq_zero_of_minkowskiInner_self_eq_zero ho.1 hv hvv0
    subst hv0
    simp [hφ0]
  · simp [hφ0]

/-- On $H^n$, $t \mapsto \mathrm{Exp}_o(t v)$ is a symmetric space homomorphism from
$(\mathbb{R}, \cdot)$ to $(H^n, \cdot)$ for every $o \in H^n$ and $v \in T_o H^n$
(Proposition 2.3). -/
theorem hyperbolicExp_ray_isSymHom {n : ℕ}
    {o : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : minkowskiInner v o = 0) :
    IsSymHom (fun t : ℝ ↦
      (⟨hyperbolicExp o (t • v), hyperbolicExp_mem_hyperbolic ho
        (by rw [minkowskiInner_smul_left, hv, mul_zero])⟩ : HyperbolicSpace n)) := by
  have hv_sp := minkowskiInner_self_nonpos_of_tangent ho hv
  have hφ_sq : (Real.sqrt (-minkowskiInner v v)) ^ 2 = -minkowskiInner v v :=
    Real.sq_sqrt (by linarith)
  have hov : minkowskiInner o v = 0 := by rw [minkowskiInner_comm]; exact hv
  intro s t
  apply Subtype.ext
  change hyperbolicExp o ((2 * s - t) • v) =
    hyperbolicSymMul (hyperbolicExp o (s • v)) (hyperbolicExp o (t • v))
  rw [hyperbolicExp_smul_eq ho hv, hyperbolicExp_smul_eq ho hv, hyperbolicExp_smul_eq ho hv]
  generalize hφ_eq : Real.sqrt (-minkowskiInner v v) = φ at hφ_sq ⊢
  by_cases hφ : φ = 0
  · simp only [hφ, ↓reduceIte, hyperbolicSymMul_def]
    simp [ho.1]
    module
  · have hvv : minkowskiInner v v = -φ ^ 2 := by linarith
    simp only [hφ, ↓reduceIte, hyperbolicSymMul_def, minkowskiInner_add_left,
      minkowskiInner_add_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
      ho.1, hv, hov, hvv]
    have hsinh_sub : Real.sinh ((2 * s - t) * φ) =
        Real.sinh (s * φ) * Real.cosh ((s - t) * φ) +
          Real.cosh (s * φ) * Real.sinh ((s - t) * φ) := by
      have h := Real.sinh_add (s * φ) ((s - t) * φ)
      convert h using 2
      ring
    have hsinh_b : Real.sinh (t * φ) =
        Real.sinh (s * φ) * Real.cosh ((s - t) * φ) -
          Real.cosh (s * φ) * Real.sinh ((s - t) * φ) := by
      have h := Real.sinh_sub (s * φ) ((s - t) * φ)
      convert h using 2
      ring
    have hcosh_sub : Real.cosh ((2 * s - t) * φ) =
        Real.cosh (s * φ) * Real.cosh ((s - t) * φ) +
          Real.sinh (s * φ) * Real.sinh ((s - t) * φ) := by
      have h := Real.cosh_add (s * φ) ((s - t) * φ)
      convert h using 2
      ring
    have hcosh_b : Real.cosh (t * φ) =
        Real.cosh (s * φ) * Real.cosh ((s - t) * φ) -
          Real.sinh (s * φ) * Real.sinh ((s - t) * φ) := by
      have h := Real.cosh_sub (s * φ) ((s - t) * φ)
      convert h using 2
      ring
    have hcosh_diff : Real.cosh ((s - t) * φ) =
        Real.cosh (t * φ) * Real.cosh (s * φ) -
          Real.sinh (t * φ) * Real.sinh (s * φ) := by
      have h := Real.cosh_sub (s * φ) (t * φ)
      convert h using 2 <;> ring
    have hinner_eq :
        (Real.sinh (t * φ) / φ) * ((Real.sinh (s * φ) / φ) * -φ ^ 2 + Real.cosh (s * φ) * 0) +
          Real.cosh (t * φ) * ((Real.sinh (s * φ) / φ) * 0 + Real.cosh (s * φ) * 1) =
        Real.cosh ((s - t) * φ) := by
      rw [hcosh_diff]
      field_simp
      ring
    rw [hinner_eq]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hsinh_sub, hsinh_b, hcosh_sub, hcosh_b]
    field_simp
    ring

/-- On $H^n$, $t \mapsto \mathrm{Exp}_o(t v)$ is a pointed symmetric space homomorphism from
$(\mathbb{R}, \cdot, 0)$ to $(H^n, \cdot, o)$ for every $v \in T_o H^n$ (Proposition 2.3). -/
theorem hyperbolicExp_ray_isPointedSymHom {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : minkowskiInner v (hyperbolicBasepoint n) = 0) :
    IsPointedSymHom (fun t : ℝ ↦
      (⟨hyperbolicExp (hyperbolicBasepoint n) (t • v),
        hyperbolicExp_mem_hyperbolic (hyperbolicBasepoint_mem n)
          (by rw [minkowskiInner_smul_left, hv, mul_zero])⟩ : HyperbolicSpace n)) :=
  ⟨hyperbolicExp_ray_isSymHom (hyperbolicBasepoint_mem n) hv,
    Subtype.ext (by simp [PointedSymmetricSpace.basepoint])⟩

/-- Concrete `GeodesicExpModel` on hyperbolic space $(H^n, \cdot, o)$ given by
$\mathrm{Exp}_o(\mathbf{v}) = \frac{\sinh \varphi}{\varphi} \mathbf{v} + \cosh(\varphi) o$
(Section 3.3, Proposition 2.3). -/
noncomputable def hyperbolicGeodesicExpModel (n : ℕ) :
    GeodesicExpModel (HyperbolicSpace n) (hyperbolicTangentAt (hyperbolicBasepoint n))
      Subtype.val Subtype.val where
  expMap v :=
    ⟨hyperbolicExp (hyperbolicBasepoint n) v.1,
      hyperbolicExp_mem_hyperbolic (hyperbolicBasepoint_mem n) v.2⟩
  exp_zero := Subtype.ext (hyperbolicExp_zero _)
  ray_isPointedSymHom v := hyperbolicExp_ray_isPointedSymHom v.2
  ray_hasDerivAt_zero v :=
    hasDerivAt_hyperbolicExp_smul (hyperbolicBasepoint_mem n) v.2

/-- Proposition 2.3 (Uniqueness on $H^n$): Any pointed symmetric space homomorphism
$\gamma : (\mathbb{R}, \cdot, 0) \to (H^n, \cdot, o)$ with initial velocity
$\left.\frac{d}{dt}\right|_{t=0} \gamma(t) = v$ coincides with the hyperbolic geodesic exponential
$\gamma(t) = \mathrm{Exp}_o(t v)$ for all $t \in \mathbb{R}$. -/
theorem unique_hyperbolic_pointedSymHom_of_deriv {n : ℕ}
    {γ : ℝ → HyperbolicSpace n}
    {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hhom : IsPointedSymHom γ)
    (hderiv : HasDerivAt (fun t : ℝ ↦ (γ t).1) v 0) :
    ∀ t : ℝ, (γ t).1 = hyperbolicExp (hyperbolicBasepoint n) (t • v) := by
  let o := hyperbolicBasepoint n
  have hγ0 : (γ 0).1 = o := congrArg Subtype.val hhom.2
  have hv_orth : minkowskiInner v o = 0 := by
    have hinner_self : ∀ t : ℝ,
        ⟪(γ t).1, WithLp.toLp 2 (lorentzJ n *ᵥ (γ t).1.ofLp)⟫_ℝ = 1 := fun t ↦ by
      have ht := (γ t).2.1
      rw [minkowskiInner_apply, dotProduct] at ht
      rw [PiLp.inner_apply]; simpa [mul_comm] using ht
    have hJ_deriv : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (lorentzJ n *ᵥ (γ t).1.ofLp))
        (WithLp.toLp 2 (lorentzJ n *ᵥ v.ofLp)) 0 := by
      let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        LinearMap.toContinuousLinearMap
          { toFun z := WithLp.toLp 2 (lorentzJ n *ᵥ z.ofLp)
            map_add' a b := by ext k; simp [Matrix.mulVec_add]
            map_smul' c a := by ext k; simp [Matrix.mulVec_smul] }
      simpa [L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt 0 hderiv
    have hd1 := hderiv.inner ℝ hJ_deriv
    rw [funext hinner_self] at hd1
    have hd0 := hd1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    rw [hγ0] at hd0
    have hsym : ⟪o, WithLp.toLp 2 (lorentzJ n *ᵥ v.ofLp)⟫_ℝ = minkowskiInner v o := by
      rw [minkowskiInner_comm, minkowskiInner_apply, PiLp.inner_apply, dotProduct]; simp [mul_comm]
    have hvo : ⟪v, WithLp.toLp 2 (lorentzJ n *ᵥ o.ofLp)⟫_ℝ = minkowskiInner v o := by
      rw [minkowskiInner_apply, PiLp.inner_apply, dotProduct]; simp [mul_comm]
    rw [hsym, hvo] at hd0; linarith
  let β : ℝ → HyperbolicSpace n := fun s ↦
    ⟨hyperbolicExp o (s • v), hyperbolicExp_mem_hyperbolic (hyperbolicBasepoint_mem n)
      (by rw [minkowskiInner_smul_left, hv_orth, mul_zero])⟩
  have hβ_hom : IsPointedSymHom β := hyperbolicExp_ray_isPointedSymHom hv_orth
  let a : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ (γ s).1
  let b : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun s ↦ (β s).1
  have ha0 : a 0 = o := hγ0
  have hb0 : b 0 = o := congrArg Subtype.val hβ_hom.2
  have hinner_o : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      minkowskiInner z o = z.ofLp (Fin.last n) := fun z ↦ by
    rw [minkowskiInner_eq_sum]; simp [o, hyperbolicBasepoint_ofLp, Fin.castSucc_ne_last]
  have hdbl_of_hom : ∀ (η : ℝ → HyperbolicSpace n), IsPointedSymHom η →
      ∀ s : ℝ, (η (2 * s)).1 = (2 * (η s).1.ofLp (Fin.last n)) • (η s).1 - o := by
    intro η hη s
    have h := congrArg Subtype.val (hη.1 s 0)
    rw [real_symMul_eq, sub_zero] at h
    change (η (2 * s)).1 = hyperbolicSymMul (η s).1 (η 0).1 at h
    have hη0 : (η 0).1 = o := congrArg Subtype.val hη.2
    rw [hη0, hyperbolicSymMul_def, hinner_o] at h; exact h
  have ha_dbl : ∀ s : ℝ, a (2 * s) = (2 * (a s).ofLp (Fin.last n)) • a s - o :=
    hdbl_of_hom γ hhom
  have hb_dbl : ∀ s : ℝ, b (2 * s) = (2 * (b s).ofLp (Fin.last n)) • b s - o :=
    hdbl_of_hom β hβ_hom
  have hdbl_eq : ∀ m : ℕ, ∀ u : ℝ,
      a u = b u → a ((2 : ℝ) ^ m * u) = b ((2 : ℝ) ^ m * u) := by
    intro m; induction m with
    | zero => intro u hu; simpa using hu
    | succ m ih =>
      intro u hu
      rw [show (2 : ℝ) ^ (m + 1) * u = 2 * ((2 : ℝ) ^ m * u) by ring, ha_dbl, hb_dbl, ih u hu]
  let sp : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := fun w ↦
    WithLp.toLp 2 (fun i : Fin n ↦ w.ofLp i.castSucc)
  have hnorm_decomp : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      ‖w‖ ^ 2 = (w.ofLp (Fin.last n)) ^ 2 + ‖sp w‖ ^ 2 := fun w ↦ by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp only [sp, Real.norm_eq_abs, sq_abs]; ring
  have hsp_le : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), ‖sp w‖ ≤ ‖w‖ := fun w ↦ by
    nlinarith [hnorm_decomp w, norm_nonneg w, norm_nonneg (sp w), sq_nonneg (w.ofLp (Fin.last n))]
  have hlast_le : ∀ w : EuclideanSpace ℝ (Fin (n + 1)), |w.ofLp (Fin.last n)| ≤ ‖w‖ := fun w ↦ by
    nlinarith [hnorm_decomp w, norm_nonneg w, abs_nonneg (w.ofLp (Fin.last n)),
      sq_abs (w.ofLp (Fin.last n)), sq_nonneg ‖sp w‖]
  have ho_norm : ‖o‖ = 1 := by
    have h := hnorm_decomp o
    have hsp0 : sp o = 0 := by ext i; simp [sp, o, hyperbolicBasepoint_ofLp, Fin.castSucc_ne_last]
    have hlast1 : o.ofLp (Fin.last n) = 1 := by simp [o, hyperbolicBasepoint_ofLp]
    rw [hsp0, hlast1, norm_zero] at h; nlinarith [norm_nonneg o]
  have hsp_sub_o : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), ‖sp z‖ ≤ ‖z - o‖ := fun z ↦ by
    have hsp : sp (z - o) = sp z := by
      ext i; simp [sp, o, hyperbolicBasepoint_ofLp, Fin.castSucc_ne_last]
    rw [← hsp]; exact hsp_le (z - o)
  have hlast_sub_o : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      |z.ofLp (Fin.last n) - 1| ≤ ‖z - o‖ := fun z ↦ by
    have hl : (z - o).ofLp (Fin.last n) = z.ofLp (Fin.last n) - 1 := by
      simp [o, hyperbolicBasepoint_ofLp]
    rw [← hl]; exact hlast_le (z - o)
  have hmink_self : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      minkowskiInner z z = (z.ofLp (Fin.last n)) ^ 2 - ‖sp z‖ ^ 2 := fun z ↦ by
    rw [minkowskiInner_eq_sum, PiLp.norm_sq_eq_of_L2]
    simp only [sp, Real.norm_eq_abs, sq_abs]
    simp only [sq]
  have htime_diff : ∀ x y : HyperbolicSpace n,
      2 * |x.1.ofLp (Fin.last n) - y.1.ofLp (Fin.last n)| ≤
        (‖x.1 - o‖ + ‖y.1 - o‖) * ‖x.1 - y.1‖ := by
    intro x y
    have hx0 := x.2.1; have hy0 := y.2.1
    rw [hmink_self] at hx0 hy0
    set xt := x.1.ofLp (Fin.last n); set yt := y.1.ofLp (Fin.last n)
    have hxt1 : 1 ≤ xt := by nlinarith [sq_nonneg ‖sp x.1‖, x.2.2]
    have hyt1 : 1 ≤ yt := by nlinarith [sq_nonneg ‖sp y.1‖, y.2.2]
    have hdiff_sq : (xt + yt) * (xt - yt) = ⟪sp x.1 + sp y.1, sp x.1 - sp y.1⟫_ℝ := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm (sp y.1),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
    have hsp_sub : sp x.1 - sp y.1 = sp (x.1 - y.1) := by ext i; simp [sp]
    have habs_prod : (xt + yt) * |xt - yt| = |(xt + yt) * (xt - yt)| := by
      rw [abs_mul, abs_of_pos (show 0 < xt + yt by linarith)]
    calc 2 * |xt - yt|
        ≤ (xt + yt) * |xt - yt| := by nlinarith [abs_nonneg (xt - yt)]
      _ = |⟪sp x.1 + sp y.1, sp x.1 - sp y.1⟫_ℝ| := by rw [habs_prod, hdiff_sq]
      _ ≤ ‖sp x.1 + sp y.1‖ * ‖sp x.1 - sp y.1‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖sp x.1‖ + ‖sp y.1‖) * ‖x.1 - y.1‖ := by
          rw [hsp_sub]
          exact mul_le_mul (norm_add_le _ _) (hsp_le _) (norm_nonneg _) (by positivity)
      _ ≤ (‖x.1 - o‖ + ‖y.1 - o‖) * ‖x.1 - y.1‖ :=
          mul_le_mul_of_nonneg_right (add_le_add (hsp_sub_o x.1) (hsp_sub_o y.1)) (norm_nonneg _)
  let d : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun u ↦ a u - b u
  have hd_step : ∀ u : ℝ, ‖a u - o‖ ≤ 1 →
      ‖d (2 * u)‖ ≤ 2 * Real.exp (‖a u - o‖ + 2 * ‖b u - o‖) * ‖d u‖ := by
    intro u hau1
    set at_ := (a u).ofLp (Fin.last n); set bt := (b u).ofLp (Fin.last n)
    have halg : d (2 * u) =
        (2 : ℝ) • d u + (2 * (bt - 1)) • d u + (2 * (at_ - bt)) • a u := by
      dsimp only [d]; rw [ha_dbl, hb_dbl]
      change (2 * at_) • a u - o - ((2 * bt) • b u - o) = _; module
    have hau_norm : ‖a u‖ ≤ 2 := by
      have h1 : ‖a u‖ ≤ ‖a u - o‖ + ‖o‖ := by
        simpa [sub_add_cancel] using norm_add_le (a u - o) o
      linarith [ho_norm]
    have h1_norm : ‖(2 : ℝ) • d u‖ = 2 * ‖d u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2_norm : ‖(2 * (bt - 1)) • d u‖ ≤ 2 * ‖b u - o‖ * ‖d u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have hb_last := hlast_sub_o (b u)
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h3_norm : ‖(2 * (at_ - bt)) • a u‖ ≤ 2 * (‖a u - o‖ + ‖b u - o‖) * ‖d u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
      have htd : 2 * |at_ - bt| ≤ (‖a u - o‖ + ‖b u - o‖) * ‖d u‖ := htime_diff (γ u) (β u)
      calc 2 * |at_ - bt| * ‖a u‖
          ≤ ((‖a u - o‖ + ‖b u - o‖) * ‖d u‖) * 2 :=
            mul_le_mul htd hau_norm (norm_nonneg _) (by positivity)
        _ = 2 * (‖a u - o‖ + ‖b u - o‖) * ‖d u‖ := by ring
    have hsum_le : ‖d (2 * u)‖ ≤ 2 * (1 + (‖a u - o‖ + 2 * ‖b u - o‖)) * ‖d u‖ := by
      rw [halg]
      have htri1 := norm_add_le ((2 : ℝ) • d u + (2 * (bt - 1)) • d u) ((2 * (at_ - bt)) • a u)
      have htri2 := norm_add_le ((2 : ℝ) • d u) ((2 * (bt - 1)) • d u)
      linarith
    have hexp_le : 1 + (‖a u - o‖ + 2 * ‖b u - o‖) ≤
        Real.exp (‖a u - o‖ + 2 * ‖b u - o‖) := by
      linarith [Real.add_one_le_exp (‖a u - o‖ + 2 * ‖b u - o‖)]
    exact hsum_le.trans (by gcongr)
  intro t
  by_cases ht : t = 0
  · subst ht; change a 0 = b 0; rw [ha0, hb0]
  · have hb_deriv : HasDerivAt b v 0 :=
      hasDerivAt_hyperbolicExp_smul (hyperbolicBasepoint_mem n) hv_orth
    have hd_deriv : HasDerivAt d 0 0 := by convert hderiv.sub hb_deriv using 1; simp [sub_self]
    have hd0 : d 0 = 0 := by simp [d, ha0, hb0]
    have hseq : Filter.Tendsto (fun k : ℕ ↦ t / (2 : ℝ) ^ k) Filter.atTop
        (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_ne_zero ht (pow_ne_zero k two_ne_zero)⟩
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hscale_lim : ∀ {f : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
        {y₀ w : EuclideanSpace ℝ (Fin (n + 1))},
        f 0 = y₀ → HasDerivAt f w 0 →
        Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖f (t / (2 : ℝ) ^ k) - y₀‖) Filter.atTop
          (nhds (|t| * ‖w‖)) := by
      intro f y₀ w hf0 hfd
      have hmul := Filter.Tendsto.const_mul |t| ((hfd.tendsto_slope_zero.comp hseq).norm)
      refine hmul.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, hf0, norm_smul, Real.norm_eq_abs, abs_inv, abs_div]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
      rw [abs_of_pos h2k]; field_simp
    have hd_lim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖d (t / (2 : ℝ) ^ k)‖)
        Filter.atTop (nhds 0) := by
      simpa using hscale_lim hd0 hd_deriv
    let C : ℝ := 3 * |t| * ‖v‖ + 1
    have hC_pos : 0 < C := by positivity
    have hsum_lim : Filter.Tendsto
        (fun k : ℕ ↦ (2 : ℝ) ^ k *
          (‖a (t / (2 : ℝ) ^ k) - o‖ + 2 * ‖b (t / (2 : ℝ) ^ k) - o‖))
        Filter.atTop (nhds (3 * |t| * ‖v‖)) := by
      have h := (hscale_lim ha0 hderiv).add ((hscale_lim hb0 hb_deriv).const_mul 2)
      rw [show |t| * ‖v‖ + 2 * (|t| * ‖v‖) = 3 * |t| * ‖v‖ by ring] at h
      exact h.congr fun k ↦ by ring
    have hev1 : ∀ᶠ k : ℕ in Filter.atTop,
        (2 : ℝ) ^ k * (‖a (t / (2 : ℝ) ^ k) - o‖ + 2 * ‖b (t / (2 : ℝ) ^ k) - o‖) < C :=
      hsum_lim.eventually (gt_mem_nhds (by dsimp [C]; linarith))
    have hev2 : ∀ᶠ k : ℕ in Filter.atTop, C < (2 : ℝ) ^ k :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (Filter.eventually_gt_atTop C)
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    have hstep_k₀ : ∀ m : ℕ,
        ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ ≤
          2 * Real.exp (C * (2 : ℝ)⁻¹ ^ (m + 1)) * ‖d (t / (2 : ℝ) ^ (k₀ + m + 1))‖ := by
      intro m
      rw [show t / (2 : ℝ) ^ (k₀ + m) = 2 * (t / (2 : ℝ) ^ (k₀ + m + 1)) by
        rw [pow_succ]; field_simp]
      have hk := hk₀ (k₀ + m + 1) (by omega)
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k₀ + m + 1) := pow_pos zero_lt_two _
      have hsum_div :
          ‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - o‖ + 2 * ‖b (t / (2 : ℝ) ^ (k₀ + m + 1)) - o‖ ≤
            C / (2 : ℝ) ^ (k₀ + m + 1) := (le_div_iff₀' h2pos).mpr hk.1.le
      have hau1 : ‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - o‖ ≤ 1 := by
        have hlt1 : C / (2 : ℝ) ^ (k₀ + m + 1) < 1 := (div_lt_one h2pos).mpr hk.2
        linarith [norm_nonneg (b (t / (2 : ℝ) ^ (k₀ + m + 1)) - o)]
      have hdiv_le :
          ‖a (t / (2 : ℝ) ^ (k₀ + m + 1)) - o‖ + 2 * ‖b (t / (2 : ℝ) ^ (k₀ + m + 1)) - o‖ ≤
            C * (2 : ℝ)⁻¹ ^ (m + 1) := by
        have h2 : C / (2 : ℝ) ^ (k₀ + m + 1) ≤ C / (2 : ℝ) ^ (m + 1) :=
          div_le_div_of_nonneg_left hC_pos.le (pow_pos zero_lt_two _)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        exact (hsum_div.trans h2).trans_eq (by rw [div_eq_mul_inv, inv_pow])
      exact (hd_step _ hau1).trans (by gcongr)
    have hiter : ∀ m : ℕ, ‖d (t / (2 : ℝ) ^ k₀)‖ ≤
        (2 : ℝ) ^ m * Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) *
          ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        calc ‖d (t / (2 : ℝ) ^ k₀)‖
            ≤ (2 : ℝ) ^ m * Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) *
                (2 * Real.exp (C * (2 : ℝ)⁻¹ ^ (m + 1)) *
                  ‖d (t / (2 : ℝ) ^ (k₀ + (m + 1)))‖) :=
              ih.trans (mul_le_mul_of_nonneg_left (hstep_k₀ m) (by positivity))
          _ = (2 : ℝ) ^ (m + 1) *
                Real.exp (∑ j ∈ Finset.range (m + 1), C * (2 : ℝ)⁻¹ ^ (j + 1)) *
                ‖d (t / (2 : ℝ) ^ (k₀ + (m + 1)))‖ := by
              rw [Finset.sum_range_succ, Real.exp_add, pow_succ]; ring
    have hgeom_le : ∀ m : ℕ, (∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (j + 1)) ≤ 1 := fun m ↦ by
      have hsum_eq : ∀ r : ℕ, (∑ j ∈ Finset.range r, (2 : ℝ)⁻¹ ^ (j + 1)) =
          1 - (2 : ℝ)⁻¹ ^ r := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, ihr, pow_succ]; ring
      rw [hsum_eq]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) m]
    have hbound : ∀ m : ℕ, ‖d (t / (2 : ℝ) ^ k₀)‖ ≤
        (Real.exp C / (2 : ℝ) ^ k₀) * ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖) := by
      intro m
      have hexp_bound :
          Real.exp (∑ j ∈ Finset.range m, C * (2 : ℝ)⁻¹ ^ (j + 1)) ≤ Real.exp C := by
        rw [← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by nlinarith [hgeom_le m])
      calc ‖d (t / (2 : ℝ) ^ k₀)‖
          ≤ (2 : ℝ) ^ m * Real.exp C * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖ :=
            (hiter m).trans (by gcongr)
        _ = (Real.exp C / (2 : ℝ) ^ k₀) *
              ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖) := by
            have h2k₀ : (2 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero k₀ two_ne_zero
            rw [pow_add]; field_simp
    have htail_lim : Filter.Tendsto
        (fun m : ℕ ↦ (Real.exp C / (2 : ℝ) ^ k₀) *
          ((2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖))
        Filter.atTop (nhds 0) := by
      have h1 := (Filter.tendsto_add_atTop_iff_nat k₀).mpr hd_lim
      have h2 : Filter.Tendsto
          (fun m : ℕ ↦ (2 : ℝ) ^ (k₀ + m) * ‖d (t / (2 : ℝ) ^ (k₀ + m))‖)
          Filter.atTop (nhds 0) := h1.congr fun m ↦ by rw [add_comm]
      simpa using h2.const_mul (Real.exp C / (2 : ℝ) ^ k₀)
    have hd_k₀_le : ‖d (t / (2 : ℝ) ^ k₀)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htail_lim (Filter.Eventually.of_forall hbound)
    have hab_k₀ : a (t / (2 : ℝ) ^ k₀) = b (t / (2 : ℝ) ^ k₀) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hd_k₀_le)
    have h2k₀ : (2 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero k₀ two_ne_zero
    change a t = b t
    rw [show t = (2 : ℝ) ^ k₀ * (t / (2 : ℝ) ^ k₀) by field_simp]
    exact hdbl_eq k₀ (t / (2 : ℝ) ^ k₀) hab_k₀

/-- Algorithm 6 midpoint identity (`CSI.tex` line 783): for $y \in H^n$ and $\theta \in T_y H^n$
with $\varphi = \sqrt{-\langle \theta, \theta \rangle} \ne 0$,
$\mathrm{Exp}_y(\theta / 2) = \frac{\sinh(\varphi / 2)}{\varphi} \theta + \cosh(\varphi / 2) y$. -/
theorem hyperbolicExp_half_eq {n : ℕ} {y θ : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : minkowskiInner y y = 1 ∧ 0 < y.ofLp (Fin.last n))
    (hθ : minkowskiInner θ y = 0)
    (hφ : Real.sqrt (-minkowskiInner θ θ) ≠ 0) :
    hyperbolicExp y ((2 : ℝ)⁻¹ • θ) =
      (Real.sinh (Real.sqrt (-minkowskiInner θ θ) / 2) / Real.sqrt (-minkowskiInner θ θ)) • θ +
        Real.cosh (Real.sqrt (-minkowskiInner θ θ) / 2) • y := by
  rw [hyperbolicExp_smul_eq hy hθ ((2 : ℝ)⁻¹)]
  simp only [hφ, ↓reduceIte, show (2 : ℝ)⁻¹ * Real.sqrt (-minkowskiInner θ θ) =
    Real.sqrt (-minkowskiInner θ θ) / 2 by ring]

/-- Parallel transport inverse along a hyperbolic geodesic with midpoint
$s = \mathrm{Exp}_o(\theta / 2)$ (Eq. (36)):
$\Gamma_\theta^{-1} v = -T\sigma_s v = v - 2 \langle s, v \rangle s$. -/
noncomputable def hyperbolicParallelTransportInv {n : ℕ}
    (s v : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  v - (2 * minkowskiInner s v) • s

/-- Verification of Eq. (36) (`CSI.tex` lines 709–712):
$\Gamma_\theta^{-1} v = -T\sigma_s v = (I - 2 s \langle s, \_ \rangle) v$. -/
theorem hyperbolicParallelTransportInv_eq_neg_reflection {n : ℕ}
    (s v : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicParallelTransportInv s v =
      WithLp.toLp 2 ((-hyperbolicReflectionMatrix s) *ᵥ v.ofLp) := by
  have h := hyperbolicReflectionMatrix_mulVec s v
  ext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) h
  simpa [hyperbolicParallelTransportInv, Matrix.neg_mulVec] using
    (congrArg Neg.neg hi).symm

/-- Inverse parallel transport $\Gamma_\theta^{-1}$ maps $T_{\mathrm{Exp}_o(\theta)} H^n$ into
$T_o H^n$ when $s = \mathrm{Exp}_o(\theta / 2)$ (Section 3.3). -/
theorem hyperbolicParallelTransportInv_mem_tangent {n : ℕ}
    {o θ v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : minkowskiInner o o = 1 ∧ 0 < o.ofLp (Fin.last n))
    (hθ : minkowskiInner θ o = 0)
    (hv : minkowskiInner v (hyperbolicExp o θ) = 0) :
    minkowskiInner (hyperbolicParallelTransportInv (hyperbolicExp o ((2 : ℝ)⁻¹ • θ)) v) o = 0 := by
  have hθ_sp := minkowskiInner_self_nonpos_of_tangent ho hθ
  set φ := Real.sqrt (-minkowskiInner θ θ)
  have hφ_sq : φ ^ 2 = -minkowskiInner θ θ := Real.sq_sqrt (by linarith)
  have hhalf_φ : Real.sqrt (-minkowskiInner ((2 : ℝ)⁻¹ • θ) ((2 : ℝ)⁻¹ • θ)) = φ / 2 := by
    have hinner_half : -minkowskiInner ((2 : ℝ)⁻¹ • θ) ((2 : ℝ)⁻¹ • θ) = (φ / 2) ^ 2 := by
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right]
      linarith
    rw [hinner_half, Real.sqrt_sq (by positivity)]
  have hexp_half : hyperbolicExp o ((2 : ℝ)⁻¹ • θ) =
      if φ / 2 = 0 then o
      else (Real.sinh (φ / 2) / (φ / 2)) • ((2 : ℝ)⁻¹ • θ) + Real.cosh (φ / 2) • o := by
    dsimp only [hyperbolicExp]
    rw [hhalf_φ]
  by_cases hφ : φ = 0
  · have hhalf0 : φ / 2 = 0 := by simp [hφ]
    simp only [hexp_half, hhalf0, ↓reduceIte, hyperbolicParallelTransportInv,
      minkowskiInner_sub_left, minkowskiInner_smul_left, ho.1, minkowskiInner_comm v o]
    simp only [hyperbolicExp, φ, hφ, ↓reduceIte] at hv
    rw [minkowskiInner_comm] at hv
    linarith
  · have hhalf_ne : φ / 2 ≠ 0 := div_ne_zero hφ two_ne_zero
    have hv_eq : (Real.sinh φ / φ) * minkowskiInner θ v + Real.cosh φ * minkowskiInner o v = 0 := by
      have hv' := hv
      simp only [hyperbolicExp, φ, hφ, ↓reduceIte, minkowskiInner_add_right,
        minkowskiInner_smul_right] at hv'
      rw [minkowskiInner_comm v θ, minkowskiInner_comm v o] at hv'
      exact hv'
    have hs_inner_o : minkowskiInner (hyperbolicExp o ((2 : ℝ)⁻¹ • θ)) o = Real.cosh (φ / 2) := by
      simp only [hexp_half, hhalf_ne, ↓reduceIte, minkowskiInner_add_left, minkowskiInner_smul_left,
        ho.1, hθ]
      ring
    have hs_inner_v : minkowskiInner (hyperbolicExp o ((2 : ℝ)⁻¹ • θ)) v =
        (Real.sinh (φ / 2) / (φ / 2) * (2 : ℝ)⁻¹) * minkowskiInner θ v +
          Real.cosh (φ / 2) * minkowskiInner o v := by
      simp only [hexp_half, hhalf_ne, ↓reduceIte, minkowskiInner_add_left,
        minkowskiInner_smul_left]
      ring
    simp only [hyperbolicParallelTransportInv, minkowskiInner_sub_left, minkowskiInner_smul_left,
      hs_inner_o, hs_inner_v, minkowskiInner_comm v o]
    have hsinh_dbl : Real.sinh φ = 2 * Real.sinh (φ / 2) * Real.cosh (φ / 2) := by
      have h := Real.sinh_two_mul (φ / 2)
      rwa [mul_div_cancel₀ _ two_ne_zero] at h
    have hcosh_dbl : Real.cosh φ = 2 * Real.cosh (φ / 2) ^ 2 - 1 := by
      have h := Real.cosh_two_mul (φ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h
      linarith [Real.cosh_sq_sub_sinh_sq (φ / 2)]
    have hcoeff_sinh : 2 * Real.cosh (φ / 2) * (Real.sinh (φ / 2) / (φ / 2) * (2 : ℝ)⁻¹) =
        Real.sinh φ / φ := by
      rw [hsinh_dbl]
      field_simp
    have hcoeff_cosh : 1 - 2 * Real.cosh (φ / 2) * Real.cosh (φ / 2) = -Real.cosh φ := by
      rw [hcosh_dbl]
      ring
    calc minkowskiInner o v -
          2 * ((Real.sinh (φ / 2) / (φ / 2) * (2 : ℝ)⁻¹) * minkowskiInner θ v +
              Real.cosh (φ / 2) * minkowskiInner o v) * Real.cosh (φ / 2)
        = (1 - 2 * Real.cosh (φ / 2) * Real.cosh (φ / 2)) * minkowskiInner o v -
            (2 * Real.cosh (φ / 2) * (Real.sinh (φ / 2) / (φ / 2) * (2 : ℝ)⁻¹)) *
              minkowskiInner θ v := by ring
      _ = -((Real.sinh φ / φ) * minkowskiInner θ v +
              Real.cosh φ * minkowskiInner o v) := by
          rw [hcoeff_sinh, hcoeff_cosh]; ring
      _ = 0 := by rw [hv_eq, neg_zero]

/-- Stage equations for Canonical Hyperbolic Integrator (CHI, Algorithm 6,
`alg:hyperbolic_integration`): for each stage $i = 1, \dots, r$,
$\theta_i = \sum_{j=1}^r a_{i,j} \tilde{K}_j \in T_{y_\ell} H^n$,
$K_i = h F(y_\ell)$ if $\varphi_i = 0$ else
$\Gamma_{\theta_i}^{-1}(h F(\mathrm{Exp}_{y_\ell}(\theta_i)))$ with
$s = \mathrm{Exp}_{y_\ell}(\theta_i / 2)$, and
$\tilde{K}_i = \mathrm{dExp}_{\theta_i}^{-1}(K_i)$. -/
def IsCHIStageSolution {s n : ℕ} (B : ButcherTableau s) (h : ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin (n + 1)))
    (Ktilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i : Fin s,
    let θᵢ := ∑ j : Fin s, B.matrix i j • Ktilde j
    let φᵢ := Real.sqrt (-minkowskiInner θᵢ θᵢ)
    let Kᵢ :=
      if φᵢ = 0 then h • F y
      else hyperbolicParallelTransportInv (hyperbolicExp y ((2 : ℝ)⁻¹ • θᵢ))
        (h • F (hyperbolicExp y θᵢ))
    Ktilde i = hyperbolicDExpInv θᵢ Kᵢ

/-- One step $y_{\ell+1} = \mathrm{Exp}_{y_\ell}(\sum_{j=1}^r b_j \tilde{K}_j)$ of CHI
(Algorithm 6, `alg:hyperbolic_integration`). -/
noncomputable def chiStep {s n : ℕ} (B : ButcherTableau s)
    (y : EuclideanSpace ℝ (Fin (n + 1)))
    (Ktilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  hyperbolicExp y (∑ j : Fin s, B.weights j • Ktilde j)

/-- Manifold preservation of CHI (Algorithm 6): if $y_\ell \in H^n$ and each stage increment
$\tilde{K}_j \in T_{y_\ell} H^n$, then $y_{\ell+1} \in H^n$. -/
theorem chiStep_mem_hyperbolic {s n : ℕ} (B : ButcherTableau s)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : minkowskiInner y y = 1 ∧ 0 < y.ofLp (Fin.last n))
    {Ktilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ∀ j : Fin s, minkowskiInner (Ktilde j) y = 0) :
    minkowskiInner (chiStep B y Ktilde) (chiStep B y Ktilde) = 1 ∧
      0 < (chiStep B y Ktilde).ofLp (Fin.last n) := by
  refine hyperbolicExp_mem_hyperbolic hy ?_
  have hsum : ∀ (S : Finset (Fin s)),
      minkowskiInner (∑ j ∈ S, B.weights j • Ktilde j) y = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, minkowskiInner_add_left, minkowskiInner_smul_left, hK a, ih]
      ring
  exact hsum Finset.univ

/-- Tangent-space closure of CHI stages: if $y_\ell \in H^n$ and $F$ is a tangent vector field on
$H^n$ ($\langle F(z), z \rangle = 0$ for all $z \in H^n$), then any stage solution $\tilde{K}$
satisfies $\langle \tilde{K}_i, y_\ell \rangle = 0$ for every $i$. -/
theorem IsCHIStageSolution.mem_tangent {s n : ℕ} {B : ButcherTableau s} {h : ℝ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      minkowskiInner z z = 1 ∧ 0 < z.ofLp (Fin.last n) → minkowskiInner (F z) z = 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : minkowskiInner y y = 1 ∧ 0 < y.ofLp (Fin.last n))
    {Ktilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))}
    (hstage : IsCHIStageSolution B h F y Ktilde)
    (hθ : ∀ i : Fin s, minkowskiInner (∑ j : Fin s, B.matrix i j • Ktilde j) y = 0)
    (i : Fin s) :
    minkowskiInner (Ktilde i) y = 0 := by
  have hi := hstage i
  dsimp only at hi
  set θᵢ := ∑ j : Fin s, B.matrix i j • Ktilde j
  have hθ_tan : minkowskiInner θᵢ y = 0 := hθ i
  set Kᵢ := if Real.sqrt (-minkowskiInner θᵢ θᵢ) = 0 then h • F y
      else hyperbolicParallelTransportInv (hyperbolicExp y ((2 : ℝ)⁻¹ • θᵢ))
        (h • F (hyperbolicExp y θᵢ))
  have hKᵢ_tan : minkowskiInner Kᵢ y = 0 := by
    dsimp only [Kᵢ]
    split_ifs with hφ
    · rw [minkowskiInner_smul_left, hF y hy, mul_zero]
    · refine hyperbolicParallelTransportInv_mem_tangent hy hθ_tan ?_
      rw [minkowskiInner_smul_left, hF (hyperbolicExp y θᵢ)
        (hyperbolicExp_mem_hyperbolic hy hθ_tan), mul_zero]
  rw [hi]
  simp only [hyperbolicDExpInv]
  split_ifs with hφ
  · exact hKᵢ_tan
  · simp only [hyperbolicOrthProj, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_sub_left, hKᵢ_tan, hθ_tan]
    ring

end HyperbolicIntegrator

end Papers.arxiv_2308_16012
