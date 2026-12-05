module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "A parametrisation method for high-order phase reduction in coupled oscillator
   networks", arXiv:2306.03320 (v1), https://arxiv.org/abs/2306.03320. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2306_03320.Reducibility

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Floquet Reducibility for Hyperbolic Periodic Orbits

Formalization of Section 5 (`Floquetsection`, Theorem `\ref{floquetreducible}`, equation
`\eqref{fastmapperiodic}`) of `arXiv:2306.03320v1`, verified under standard Lean axioms.

## Main declarations
* `variationalMatrixPath`, `IsHyperbolicPeriodicOrbit`, `floquetNormalFrame`
* `floquetreducible_of_mem_range_exp`, `floquetreducible_fin_two`, `floquetreducible_double_cover`
* `twistedRingField`, `twistedRingOrbit`, `twistedRing_not_isReducibleTorus`,
  `twistedRing_double_cover_reducible`, `floquetreducible_counterexample`

## Source correspondence
* Theorem `\ref{floquetreducible}` and `\eqref{fastmapperiodic}`: `IsHyperbolicPeriodicOrbit`,
  `floquetNormalFrame`, `floquetreducible_of_mem_range_exp`, `floquetreducible_fin_two`,
  `floquetreducible_double_cover`, `floquetreducible_counterexample`.

## Formalization Notes
See `README.md#formalization-notes` for the real-logarithm and double-cover refinement of
Theorem `\ref{floquetreducible}`, witnessed by `floquetreducible_counterexample`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Real Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2306_03320

/-! ### 1. Variational matrix ODE, monodromy, and hyperbolic periodic orbits -/

/-- The variational matrix path $t \mapsto {\bf F}'(X(t))$ along a curve $X : \mathbb{R} \to
\mathbb{R}^M$ of a vector field ${\bf F} : \mathbb{R}^M \to \mathbb{R}^M$. -/
@[expose]
noncomputable def variationalMatrixPath {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M) (t : ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F (X t)).toLinearMap

theorem variationalMatrixPath_def {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M) (t : ℝ) :
    variationalMatrixPath F X t = LinearMap.toMatrix' (fderiv ℝ F (X t)).toLinearMap := rfl

@[simp]
theorem variationalMatrixPath_mulVec {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M) (t : ℝ)
    (v : Vec M) :
    variationalMatrixPath F X t *ᵥ v = fderiv ℝ F (X t) v := by
  change (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℝ F (X t)).toLinearMap)) v = _
  rw [Matrix.toLin'_toMatrix']; rfl

/-- Continuity of `variationalMatrixPath F X` when `F` is $C^1$ and `X` is continuous. -/
theorem continuous_variationalMatrixPath {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    (hF : ContDiff ℝ 1 F) (hX : Continuous X) : Continuous (variationalMatrixPath F X) := by
  have hfd : Continuous (fderiv ℝ F) :=
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 0)).1 hF).2.2.continuous
  refine continuous_matrix fun i j ↦ ?_
  simp only [variationalMatrixPath, LinearMap.toMatrix'_apply]
  exact (continuous_apply i).comp ((hfd.comp hX).clm_apply continuous_const)

/-- Periodicity of `X` transfers to `variationalMatrixPath F X`. -/
theorem periodic_variationalMatrixPath {M : ℕ} (F : Vec M → Vec M) {X : ℝ → Vec M} {T : ℝ}
    (hper : Function.Periodic X T) : Function.Periodic (variationalMatrixPath F X) T :=
  fun t ↦ by simp [variationalMatrixPath, hper t]

/-- Smoothness of `variationalMatrixPath F X` when `F` and `X` are smooth. -/
theorem contDiff_variationalMatrixPath {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hX : ContDiff ℝ (⊤ : ℕ∞) X) :
    ContDiff ℝ (⊤ : ℕ∞) (variationalMatrixPath F X) := by
  let toMat : (Vec M →L[ℝ] Vec M) →L[ℝ] Matrix (Fin M) (Fin M) ℝ :=
    ({ toFun := fun L ↦ LinearMap.toMatrix' L.toLinearMap
       map_add' := fun _ _ ↦ by ext i j; simp [LinearMap.toMatrix'_apply]
       map_smul' := fun _ _ ↦ by ext i j; simp [LinearMap.toMatrix'_apply] } :
      (Vec M →L[ℝ] Vec M) →ₗ[ℝ] Matrix (Fin M) (Fin M) ℝ).toContinuousLinearMap
  exact toMat.contDiff.comp ((contDiff_infty_iff_fderiv.1 hF).2.comp hX)

/-- Tangent orbit derivative identity: differentiating $\dot X(t) = {\bf F}(X(t))$ gives
$\frac{d}{dt} \dot X(t) = {\bf F}'(X(t)) \cdot \dot X(t)$. -/
theorem hasDerivAt_deriv_of_hasDerivAt {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    (hF : ContDiff ℝ 2 F) (hode : ∀ s, HasDerivAt X (F (X s)) s) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv X s) (variationalMatrixPath F X t *ᵥ deriv X t) t := by
  have heq : (fun s ↦ deriv X s) = fun s ↦ F (X s) := funext fun s ↦ (hode s).deriv
  rw [heq, (hode t).deriv, variationalMatrixPath_mulVec]
  exact ((hF.differentiable (by simp)) (X t)).hasFDerivAt.comp_hasDerivAt t (hode t)

/-- The tangent velocity along an integral curve `X` of `F` evolves by the Dyson propagator of
`variationalMatrixPath F X`. -/
theorem deriv_eq_dysonSeriesLeft_mulVec {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    (hF : ContDiff ℝ 2 F) (hode : ∀ s, HasDerivAt X (F (X s)) s) (t : ℝ) :
    deriv X t = TauCeti.dysonSeriesLeft (variationalMatrixPath F X) t *ᵥ deriv X 0 := by
  have hX : Continuous X := continuous_iff_continuousAt.2 fun s ↦ (hode s).continuousAt
  exact TauCeti.eq_dysonSeriesLeft_mulVec (continuous_variationalMatrixPath (hF.of_le (by norm_num))
    hX) (hasDerivAt_deriv_of_hasDerivAt hF hode) t

/-- For a $T$-periodic orbit $X$ of $\dot x = {\bf F}(x)$, the monodromy matrix fixes
${\bf F}(X(0))$ with multiplier $1$. -/
theorem monodromyOp_mulVec_orbit_zero {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M} {T : ℝ}
    (hF : ContDiff ℝ 2 F) (hper : Function.Periodic X T)
    (hode : ∀ s, HasDerivAt X (F (X s)) s) :
    TauCeti.monodromyOp (variationalMatrixPath F X) T 0 *ᵥ F (X 0) = F (X 0) := by
  rw [TauCeti.monodromyOp_zero_right, ← (hode 0).deriv,
    ← deriv_eq_dysonSeriesLeft_mulVec hF hode T, (hode T).deriv, (hode 0).deriv]
  exact congrArg F (by simpa using hper 0)

/-- Predicate asserting that `X : ℝ → Vec M` is a hyperbolic $T$-periodic orbit of the smooth
vector field `F : Vec M → Vec M`: $T > 0$, $X$ is $T$-periodic and smooth, ${\bf F}$ is smooth,
$\dot X = {\bf F}(X)$, ${\bf F}(X(0)) \neq 0$, the Floquet multiplier $1$ of the monodromy
matrix $\Phi(T)$ has algebraic multiplicity at most $1$ (hence exact multiplicity $1$), and no
other eigenvalue of $\Phi(T)$ lies on the unit circle. -/
@[expose]
def IsHyperbolicPeriodicOrbit {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic X T ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) X ∧
    (∀ t, HasDerivAt X (F (X t)) t) ∧ F (X 0) ≠ 0 ∧
    ¬ (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 ∣
      ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map Complex.ofReal).charpoly ∧
    ∀ μ : ℂ,
      Polynomial.IsRoot
        ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map Complex.ofReal).charpoly μ →
      ‖μ‖ = 1 → μ = 1

theorem isHyperbolicPeriodicOrbit_def {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M) (T : ℝ) :
    IsHyperbolicPeriodicOrbit F X T ↔
      0 < T ∧ Function.Periodic X T ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧ ContDiff ℝ (⊤ : ℕ∞) X ∧
        (∀ t, HasDerivAt X (F (X t)) t) ∧ F (X 0) ≠ 0 ∧
        ¬ (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 ∣
          ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map Complex.ofReal).charpoly ∧
        ∀ μ : ℂ,
          Polynomial.IsRoot
            ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map Complex.ofReal).charpoly μ →
          ‖μ‖ = 1 → μ = 1 :=
  Iff.rfl

/-- A hyperbolic periodic orbit cannot live in dimension `0`: `F (X 0) ≠ 0` forces `1 ≤ M`. -/
theorem IsHyperbolicPeriodicOrbit.one_le_dim {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M} {T : ℝ}
    (h : IsHyperbolicPeriodicOrbit F X T) : 1 ≤ M := by
  by_contra hlt; have hM0 : M = 0 := by omega
  subst hM0; exact h.2.2.2.2.2.1 (Subsingleton.elim _ _)

private theorem not_sq_sub_one_dvd_charpoly_of_isHyp {M : ℕ} {F : Vec M → Vec M}
    {X : ℝ → Vec M} {T : ℝ} (h : IsHyperbolicPeriodicOrbit F X T) :
    ¬ (Polynomial.X - 1 : Polynomial ℝ) ^ 2 ∣
      (TauCeti.monodromyOp (variationalMatrixPath F X) T 0).mulVecLin.charpoly := by
  rintro ⟨q, hq⟩; apply h.2.2.2.2.2.2.1
  have hmap := congrArg (Polynomial.map Complex.ofRealHom) hq
  have hm : (TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map ⇑Complex.ofRealHom =
      (TauCeti.monodromyOp (variationalMatrixPath F X) T 0).map Complex.ofReal := rfl
  rw [Matrix.charpoly_mulVecLin, ← Matrix.charpoly_map _ Complex.ofRealHom, hm] at hmap
  exact ⟨q.map Complex.ofRealHom, by simpa using hmap⟩

/-- Along a hyperbolic periodic orbit, the $1$-eigenspace of the monodromy operator equals
$\mathrm{span}_\mathbb{R}\{{\bf F}(X(0))\}$. -/
theorem IsHyperbolicPeriodicOrbit.ker_monodromyOp_sub_one_eq_span {M : ℕ} {F : Vec M → Vec M}
    {X : ℝ → Vec M} {T : ℝ} (h : IsHyperbolicPeriodicOrbit F X T) :
    LinearMap.ker ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).mulVecLin - 1) =
      Submodule.span ℝ {F (X 0)} := by
  let Φ := TauCeti.monodromyOp (variationalMatrixPath F X) T 0
  let Tlin : Module.End ℝ (Vec M) := Φ.mulVecLin
  let S : Module.End ℝ (Vec M) := Tlin - 1
  have hndvd := not_sq_sub_one_dvd_charpoly_of_isHyp h
  have hker_le : Module.finrank ℝ (LinearMap.ker S) ≤ 1 := by
    by_contra hgt; have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker S) := by omega
    have hK' : ∀ x ∈ LinearMap.ker S, Tlin x ∈ LinearMap.ker S := fun x hx ↦ by
      have hTx : Tlin x = x := sub_eq_zero.1 (LinearMap.mem_ker.1 hx); simpa [hTx] using hx
    have hrest : Tlin.restrict hK' = 1 :=
      LinearMap.ext fun ⟨_, hx⟩ ↦ Subtype.ext (sub_eq_zero.1 (LinearMap.mem_ker.1 hx))
    have hdvd : (Tlin.restrict hK').charpoly ∣ Tlin.charpoly :=
      ⟨_, LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (LinearMap.ker S) Tlin hK'⟩
    rw [hrest, LinearMap.charpoly_one] at hdvd
    exact hndvd ((pow_dvd_pow (Polynomial.X - 1 : Polynomial ℝ) h2).trans hdvd)
  have hv₀ : F (X 0) ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact monodromyOp_mulVec_orbit_zero (h.2.2.1.of_le (by simp)) h.2.1 h.2.2.2.2.1
  have hle : Submodule.span ℝ {F (X 0)} ≤ LinearMap.ker S :=
    Submodule.span_le.2 (by simpa using hv₀)
  exact (Submodule.eq_of_le_of_finrank_le hle
    (by rw [finrank_span_singleton h.2.2.2.2.2.1]; exact hker_le)).symm

/-- Along a hyperbolic periodic orbit, $\mathbb{R}^M$ splits as
$\mathrm{span}_\mathbb{R}\{{\bf F}(X(0))\} \oplus \mathrm{im}(\Phi(T) - I)$. -/
theorem IsHyperbolicPeriodicOrbit.isCompl_span_range {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    {T : ℝ} (h : IsHyperbolicPeriodicOrbit F X T) :
    IsCompl (Submodule.span ℝ {F (X 0)})
      (LinearMap.range ((TauCeti.monodromyOp (variationalMatrixPath F X) T 0).mulVecLin - 1)) := by
  let Φ := TauCeti.monodromyOp (variationalMatrixPath F X) T 0
  let Tlin : Module.End ℝ (Vec M) := Φ.mulVecLin
  let S : Module.End ℝ (Vec M) := Tlin - 1
  have hndvd := not_sq_sub_one_dvd_charpoly_of_isHyp h
  have hinf : LinearMap.ker S ⊓ LinearMap.range S = ⊥ := by
    by_contra hne; obtain ⟨w, hw_mem, hw0⟩ := (Submodule.ne_bot_iff _).1 hne
    rcases hw_mem with ⟨hw_ker, ⟨u, rfl⟩⟩
    have hTw : Tlin (S u) = S u := sub_eq_zero.1 (LinearMap.mem_ker.1 hw_ker)
    have hTu : Tlin u = u + S u := (eq_add_of_sub_eq (rfl : Tlin u - u = S u)).trans (add_comm _ _)
    let L₁ : Submodule ℝ (Vec M) := Submodule.span ℝ {S u}
    have hL₁' : ∀ z ∈ L₁, Tlin z ∈ L₁ := fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz; rw [map_smul, hTw]
      exact L₁.smul_mem c (Submodule.subset_span (by simp))
    have hrest : Tlin.restrict hL₁' = 1 := LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext <| by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      change Tlin (c • S u) = c • S u; rw [map_smul, hTw]
    have hu_notMem : u ∉ L₁ := fun hu ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hu
      rw [← hc, map_smul, LinearMap.mem_ker.1 hw_ker, smul_zero] at hw0; exact hw0 rfl
    let Q := L₁.mapQ L₁ Tlin hL₁'
    have hQ_fix : Q (L₁.mkQ u) = L₁.mkQ u := by
      have hmk : L₁.mkQ (S u) = 0 :=
        (Submodule.Quotient.mk_eq_zero L₁).2 (Submodule.subset_span (by simp))
      have h1 : L₁.mkQ (Tlin u) = L₁.mkQ u := by rw [hTu, map_add, hmk, add_zero]
      exact (Submodule.mapQ_apply L₁ L₁ Tlin u).trans h1
    have hdetQ : (algebraMap ℝ (Module.End ℝ (Vec M ⧸ L₁)) 1 - Q).det = 0 := by
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨L₁.mkQ u, ?_, (Submodule.Quotient.mk_eq_zero L₁).not.2 hu_notMem⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, one_smul,
        hQ_fix, sub_self]
    have hdvdQ : Polynomial.X - 1 ∣ Q.charpoly := by
      rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, LinearMap.eval_charpoly]
      exact hdetQ
    have hchar := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ L₁ Tlin hL₁'
    rw [hrest, LinearMap.charpoly_one, finrank_span_singleton hw0, pow_one] at hchar
    exact hndvd (by rw [sq, hchar]; exact mul_dvd_mul_left _ hdvdQ)
  have hsum : Module.finrank ℝ ↥(LinearMap.ker S ⊔ LinearMap.range S) =
      Module.finrank ℝ (Vec M) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker S) (LinearMap.range S)
    rw [hinf, finrank_bot, add_zero] at h1; have h2 := S.finrank_range_add_finrank_ker; omega
  rw [← h.ker_monodromyOp_sub_one_eq_span]
  exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq hsum)⟩

private noncomputable def mulVecEndCLM {m : Type*} [Fintype m]
    {𝕜 : Type*} [RCLike 𝕜] (w : m → 𝕜) : Matrix m m 𝕜 →L[ℝ] (m → 𝕜) :=
  ({ toFun := fun B ↦ B *ᵥ w
     map_add' := fun B₁ B₂ ↦ Matrix.add_mulVec B₁ B₂ w
     map_smul' := fun r B ↦ by simp [Matrix.smul_mulVec] } :
    Matrix m m 𝕜 →ₗ[ℝ] (m → 𝕜)).toContinuousLinearMap

private theorem hasDerivAt_exp_smul_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m m 𝕜) (w : m → 𝕜) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ w)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ w)) t := by
  refine ((mulVecEndCLM w).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)).congr_deriv ?_
  change (A * NormedSpace.exp (t • A)) *ᵥ w = _; rw [Matrix.mulVec_mulVec]

/-- Exponential of a complex eigenvector: if `L *ᵥ w = μ • w`, then
`NormedSpace.exp (c • L) *ᵥ w = Complex.exp (c * μ) • w`. -/
theorem eig_exp_of_eig {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ} {w : n → ℂ} {μ : ℂ} (hw : L *ᵥ w = μ • w) (c : ℂ) :
    NormedSpace.exp (c • L) *ᵥ w = Complex.exp (c * μ) • w := by
  let A : Matrix n n ℂ := c • L
  have hAw : A *ᵥ w = (c * μ) • w := by rw [Matrix.smul_mulVec, hw, smul_smul]
  let M_op : (n → ℂ) →L[ℝ] (n → ℂ) := ((Matrix.mulVecLin A).restrictScalars ℝ).toContinuousLinearMap
  let u : ℝ → (n → ℂ) := fun s ↦ NormedSpace.exp (s • A) *ᵥ w
  let v : ℝ → (n → ℂ) := fun s ↦ Complex.exp ((s : ℂ) * (c * μ)) • w
  have hu : ∀ s, HasDerivAt u (M_op (u s)) s := hasDerivAt_exp_smul_mulVec A w
  have hv : ∀ s, HasDerivAt v (M_op (v s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * (c * μ)))
        ((1 * (c * μ)) * Complex.exp ((s : ℂ) * (c * μ))) s :=
      (Complex.hasDerivAt_exp ((s : ℂ) * (c * μ))).scomp s
        (Complex.ofRealCLM.hasDerivAt.mul_const (c * μ))
    refine (hexp.smul_const w).congr_deriv ?_
    simp only [M_op, v, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Matrix.mulVecLin_apply, Matrix.mulVec_smul, hAw, smul_smul, one_mul, mul_comm (c * μ)]
  have h_u := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ M_op) continuous_const hu 1
  have h_v := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ M_op) continuous_const hv 1
  have heq : u 1 = v 1 := h_u.trans (by rw [show u 0 = v 0 by simp [u, v]]; exact h_v.symm)
  simpa [u, v] using heq

/-! ### 2. Floquet reducibility (single-period, `M = 2`, and double cover) -/

private theorem flattenEquiv_fin_one_const {M : ℕ} (v : Vec M) :
    flattenEquiv (fun _ : Fin 1 ↦ M) (fun _ ↦ v) = v := by
  ext k; rw [flattenEquiv_apply]; congr 1; ext
  simpa using (finSigmaFinEquiv_one (n := fun _ : Fin 1 ↦ M) (finSigmaFinEquiv.symm k)).symm

private theorem uncoupledTorusEmbedding_fin_one_torusCoe {M : ℕ} {X : ℝ → Vec M} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic X T) (ω₀ : ℝ) (hω₀ : ω₀ = 2 * π / T) (x : Vec 1) :
    uncoupledTorusEmbedding (fun _ : Fin 1 ↦ M) (fun _ ↦ ω₀) (fun _ ↦ X) (torusCoe x) =
      X (ω₀⁻¹ * x 0) := by
  rw [uncoupledTorusEmbedding_torusCoe_of_period (fun _ : Fin 1 ↦ M) (T := fun _ ↦ T)
    (fun _ ↦ hT) (fun _ ↦ hper) (fun _ ↦ hω₀) x,
    show (fun j : Fin 1 ↦ X (ω₀⁻¹ * x j)) = fun _ : Fin 1 ↦ X (ω₀⁻¹ * x 0) from
      funext fun j ↦ by rw [Subsingleton.elim j 0]]
  exact flattenEquiv_fin_one_const _

private theorem exp_smul_mulVec_of_intertwining {k M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ)
    (L : Matrix (Fin k) (Fin k) ℝ) (A : Vec k →L[ℝ] Vec M) (hBA : ∀ u, B *ᵥ A u = A (L *ᵥ u))
    (u : Vec k) (t : ℝ) :
    NormedSpace.exp (t • B) *ᵥ A u = A (NormedSpace.exp (t • L) *ᵥ u) := by
  let M_op : Vec M →L[ℝ] Vec M := B.mulVecLin.toContinuousLinearMap
  have h1 : ∀ s, HasDerivAt (fun τ ↦ NormedSpace.exp (τ • B) *ᵥ A u)
      (M_op (NormedSpace.exp (s • B) *ᵥ A u)) s := hasDerivAt_exp_smul_mulVec B (A u)
  have h2 : ∀ s, HasDerivAt (fun τ ↦ A (NormedSpace.exp (τ • L) *ᵥ u))
      (M_op (A (NormedSpace.exp (s • L) *ᵥ u))) s := fun s ↦
    (A.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_mulVec L u s)).congr_deriv (by
      change A (L *ᵥ (NormedSpace.exp (s • L) *ᵥ u)) = B *ᵥ A (NormedSpace.exp (s • L) *ᵥ u)
      rw [hBA])
  have h_1 := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ M_op) continuous_const h1 t
  have h_2 := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ : ℝ ↦ M_op) continuous_const h2 t
  exact h_1.trans (by simpa using h_2.symm)

private theorem exp_smul_mulVec_of_eq_zero {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) {v : Vec M}
    (hv : B *ᵥ v = 0) (t : ℝ) : NormedSpace.exp (t • B) *ᵥ v = v := by
  let A : Vec 1 →L[ℝ] Vec M := (ContinuousLinearMap.proj 0 : Vec 1 →L[ℝ] ℝ).smulRight v
  have h := exp_smul_mulVec_of_intertwining B (0 : Matrix (Fin 1) (Fin 1) ℝ) A
    (fun u ↦ by simp [A, Matrix.mulVec_smul, hv]) (fun _ ↦ 1) t
  simpa [A, NormedSpace.exp_zero] using h

private theorem isCompl_map_equiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S₁ S₂ : Submodule ℝ V} (hcomp : IsCompl S₁ S₂) (e : V ≃ₗ[ℝ] V) :
    IsCompl (S₁.map e.toLinearMap) (S₂.map e.toLinearMap) := by
  refine ⟨disjoint_iff.2 (eq_bot_iff.2 ?_), codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  · rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx2⟩⟩
    obtain rfl : x₂ = x₁ := e.injective hx2
    have hbot : x₂ ∈ S₁ ⊓ S₂ := ⟨hx₁, hx₂⟩
    rw [hcomp.disjoint.eq_bot, Submodule.mem_bot] at hbot
    simp [hbot]
  · intro y _
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.1
      (by rw [hcomp.codisjoint.eq_top]; trivial : e.symm y ∈ S₁ ⊔ S₂)
    exact Submodule.mem_sup.2 ⟨e x₁, ⟨x₁, hx₁, rfl⟩, e x₂, ⟨x₂, hx₂, rfl⟩,
      by rw [← map_add, hsum, e.apply_symm_apply]⟩

private theorem ofReal_map_exp {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    (NormedSpace.exp B).map Complex.ofReal = NormedSpace.exp (B.map Complex.ofReal) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let f : Matrix n n ℝ →+* Matrix n n ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact NormedSpace.map_exp f hf B

private theorem matrix_ofReal_mulVec_eq_zero_iff {k M : ℕ} {A : Matrix (Fin M) (Fin k) ℝ}
    (hA : Function.Injective A.mulVecLin) (w : Fin k → ℂ) :
    (A.map Complex.ofReal) *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun hw ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hre : A *ᵥ (fun j ↦ (w j).re) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun hw i)
  have him : A *ᵥ (fun j ↦ (w j).im) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun hw i)
  have hwr : (fun j ↦ (w j).re) = 0 := hA (by simpa using hre : A.mulVecLin _ = A.mulVecLin 0)
  have hwi : (fun j ↦ (w j).im) = 0 := hA (by simpa using him : A.mulVecLin _ = A.mulVecLin 0)
  ext j; exact Complex.ext (congrFun hwr j) (congrFun hwi j)

private theorem scalar_mulVec {n : Type*} [Fintype n] [DecidableEq n] (μ : ℂ) (w : n → ℂ) :
    Matrix.scalar n μ *ᵥ w = μ • w := by ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

private theorem isRoot_charpoly_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {w : n → ℂ} (hw : w ≠ 0) {μ : ℂ} (heig : A *ᵥ w = μ • w) :
    Polynomial.IsRoot A.charpoly μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  exact Matrix.exists_mulVec_eq_zero_iff.1
    ⟨w, hw, by rw [Matrix.sub_mulVec, scalar_mulVec, heig, sub_self]⟩

private theorem exists_mulVec_eq_smul_of_isRoot_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {μ : ℂ} (hroot : Polynomial.IsRoot A.charpoly μ) :
    ∃ w : n → ℂ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hroot
  obtain ⟨w, hw, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hroot
  rw [Matrix.sub_mulVec, scalar_mulVec, sub_eq_zero] at h0
  exact ⟨w, hw, h0.symm⟩

private noncomputable def postCompMatrixCLM {k M : ℕ} (A : Vec k →L[ℝ] Vec M) :
    Matrix (Fin M) (Fin M) ℝ →L[ℝ] (Vec k →L[ℝ] Vec M) :=
  ({ toFun := fun P ↦ (Matrix.toLin' P).toContinuousLinearMap.comp A
     map_add' := fun _ _ ↦ by ext u i; simp
     map_smul' := fun _ _ ↦ by ext u i; simp } :
    Matrix (Fin M) (Fin M) ℝ →ₗ[ℝ] (Vec k →L[ℝ] Vec M)).toContinuousLinearMap

/-- The Floquet normal framing $N(\phi) = P(\omega_0^{-1} \phi) A$ lifted to `Torus2Pi 1` via
`AddCircle.liftIco`. -/
@[expose]
noncomputable def floquetNormalFrame {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M)
    (B : Matrix (Fin M) (Fin M) ℝ) (A : Vec (M - 1) →L[ℝ] Vec M) (ω₀ : ℝ)
    (φ : Torus2Pi 1) : Vec (M - 1) →L[ℝ] Vec M :=
  let P := TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B
  let Pt : Matrix (Fin M) (Fin M) ℝ :=
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    AddCircle.liftIco (2 * Real.pi) 0 (fun t : ℝ ↦ P (ω₀⁻¹ * t)) (φ 0)
  (Matrix.toLin' Pt).toContinuousLinearMap.comp A

theorem floquetNormalFrame_def {M : ℕ} (F : Vec M → Vec M) (X : ℝ → Vec M)
    (B : Matrix (Fin M) (Fin M) ℝ) (A : Vec (M - 1) →L[ℝ] Vec M) (ω₀ : ℝ)
    (φ : Torus2Pi 1) :
    floquetNormalFrame F X B A ω₀ φ =
      (Matrix.toLin' (let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        AddCircle.liftIco (2 * Real.pi) 0
          (fun t : ℝ ↦ TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B (ω₀⁻¹ * t))
          (φ 0))).toContinuousLinearMap.comp A := rfl

private theorem floquetNormalFrame_torusCoe {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    {B : Matrix (Fin M) (Fin M) ℝ} (A : Vec (M - 1) →L[ℝ] Vec M) {T ω₀ : ℝ}
    (hT : 0 < T) (hω₀ : ω₀ = 2 * π / T)
    (hper : Function.Periodic (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B) T)
    (x : Vec 1) :
    floquetNormalFrame F X B A ω₀ (torusCoe x) =
      (Matrix.toLin' (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B
        (ω₀⁻¹ * x 0))).toContinuousLinearMap.comp A := by
  have hper2 : Function.Periodic
      (fun t : ℝ ↦ TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B (ω₀⁻¹ * t))
      (2 * π) := fun t ↦ by
    dsimp only
    rw [show ω₀⁻¹ * (t + 2 * π) = ω₀⁻¹ * t + T by
      rw [hω₀]; field_simp [Real.two_pi_pos.ne', hT.ne']]
    exact hper (ω₀⁻¹ * t)
  simp [floquetNormalFrame, torusCoe_apply, liftIco_twoPi_coe_of_periodic hper2 (x 0)]

private theorem isSmoothOnTorus_floquetNormalFrame {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    {B : Matrix (Fin M) (Fin M) ℝ} (A : Vec (M - 1) →L[ℝ] Vec M) {T ω₀ : ℝ}
    (hT : 0 < T) (hω₀ : ω₀ = 2 * π / T)
    (hper : Function.Periodic (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B) T) :
    IsSmoothOnTorus (floquetNormalFrame F X B A ω₀) := by
  rw [isSmoothOnTorus_def, show torusLift (floquetNormalFrame F X B A ω₀) = fun x : Vec 1 ↦
      postCompMatrixCLM A (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B
        (ω₀⁻¹ * x 0)) from funext fun x ↦ floquetNormalFrame_torusCoe A hT hω₀ hper x]
  have hA_cd := contDiff_variationalMatrixPath hF hX
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) (TauCeti.dysonSeriesLeft (variationalMatrixPath F X)) := by
    rw [contDiff_infty]; intro n
    exact (TauCeti.contDiff_dysonSeriesLeft (hA_cd.of_le (WithTop.coe_le_coe.2 le_top))).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hE_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ NormedSpace.exp ((-t) • B)) :=
    (NormedSpace.contDiff_exp ℝ (k := (⊤ : ℕ∞))).comp
      (((-ContinuousLinearMap.id ℝ ℝ).smulRight B).contDiff.of_le le_top)
  have hP_cd : ContDiff ℝ (⊤ : ℕ∞)
      (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B) := by
    rw [show TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B = fun t ↦
      TauCeti.dysonSeriesLeft (variationalMatrixPath F X) t * NormedSpace.exp ((-t) • B) from
      funext fun t ↦ TauCeti.floquetPeriodicFactor_def _ _ t]
    exact hD_cd.mul hE_cd
  exact (postCompMatrixCLM A).contDiff.comp (hP_cd.comp (contDiff_const.mul
    ((ContinuousLinearMap.proj 0 : Vec 1 →L[ℝ] ℝ).contDiff.of_le le_top)))

/-- When `X` is a smooth `T`-periodic orbit of `F` with `ContDiff ℝ 1 F`, minimal period in the
sense `∀ s, X s = X 0 → ∃ k : ℤ, s = k * T` makes `uncoupledTorusEmbedding` injective. -/
theorem injective_uncoupledTorusEmbedding_of_minimalPeriod {M : ℕ} {F : Vec M → Vec M}
    {X : ℝ → Vec M} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic X T)
    (hF : ContDiff ℝ 1 F) (hX : Continuous X) (hode : ∀ t, HasDerivAt X (F (X t)) t)
    (hmin : ∀ s : ℝ, X s = X 0 → ∃ k : ℤ, s = k * T) :
    Function.Injective
      (uncoupledTorusEmbedding (fun _ : Fin 1 ↦ M) (fun _ ↦ 2 * π / T) (fun _ ↦ X)) := by
  let ω₀ : ℝ := 2 * π / T
  have hω₀_ne : ω₀ ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hT.ne'
  have hcomp_range : IsCompact (Set.range X) := by
    have himg : Set.range X = X '' Icc 0 T := by
      ext y; refine ⟨?_, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
      rintro ⟨t, rfl⟩; set k : ℤ := ⌊t / T⌋
      have hdiv : (k : ℝ) * T ≤ t ∧ t < ((k : ℝ) + 1) * T := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
        have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
        rw [div_mul_cancel₀ t hT.ne'] at h1 h2; exact ⟨h1, h2⟩
      exact ⟨t - k * T, ⟨by linarith, by linarith⟩, by
        simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using hper.int_mul (-k) t⟩
    rw [himg]; exact isCompact_Icc.image hX
  obtain ⟨R, hR⟩ := hcomp_range.isBounded.subset_closedBall (0 : Vec M)
  have hR0 : 0 ≤ R := (norm_nonneg (X 0)).trans (by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨0, rfl⟩)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Vec M) R).exists_bound_of_continuousOn
    ((contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := 0)).1 hF).2.2.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg (fderiv ℝ F 0)).trans (hK 0 (Metric.mem_closedBall_self hR0))
  have hLip : LipschitzOnWith ⟨K, hK0⟩ F (Metric.closedBall (0 : Vec M) R) :=
    (convex_closedBall (0 : Vec M) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hF.differentiable one_ne_zero x) fun x hx ↦ by exact_mod_cast hK x hx
  intro φ₁ φ₂ hφ
  obtain ⟨x₁, rfl⟩ := surjective_torusCoe φ₁; obtain ⟨x₂, rfl⟩ := surjective_torusCoe φ₂
  rw [uncoupledTorusEmbedding_fin_one_torusCoe hT hper ω₀ rfl x₁,
    uncoupledTorusEmbedding_fin_one_torusCoe hT hper ω₀ rfl x₂] at hφ
  set s₁ : ℝ := ω₀⁻¹ * x₁ 0; set s₂ : ℝ := ω₀⁻¹ * x₂ 0
  have heq_dir (sgn b : ℝ) (hb : 0 ≤ b) : X (s₁ + sgn * b) = X (s₂ + sgn * b) := by
    let g : ℝ → Vec M := fun t ↦ X (s₁ + sgn * t) - X (s₂ + sgn * t)
    have hg_cont : ContinuousOn g (Icc 0 b) :=
      ((hX.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        (hX.comp (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
    have hg_deriv : ∀ t ∈ Ico 0 b, HasDerivWithinAt g
        (sgn • (F (X (s₁ + sgn * t)) - F (X (s₂ + sgn * t)))) (Ici t) t := fun t _ ↦ by
      have hl1 : HasDerivAt (fun τ ↦ s₁ + sgn * τ) sgn t := by
        simpa using ((hasDerivAt_id t).const_mul sgn).const_add s₁
      have hl2 : HasDerivAt (fun τ ↦ s₂ + sgn * τ) sgn t := by
        simpa using ((hasDerivAt_id t).const_mul sgn).const_add s₂
      exact (((hode _).scomp t hl1 |>.sub ((hode _).scomp t hl2)).congr_deriv
        (by rw [smul_sub])).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico 0 b,
        ‖sgn • (F (X (s₁ + sgn * t)) - F (X (s₂ + sgn * t)))‖ ≤ (|sgn| * K) * ‖g t‖ + 0 :=
      fun t _ ↦ by
        rw [add_zero, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hLip.norm_sub_le (hR ⟨s₁ + sgn * t, rfl⟩) (hR ⟨s₂ + sgn * t, rfl⟩)) (abs_nonneg sgn)
    have hg0 : ‖g 0‖ ≤ (0 : ℝ) := by simp [g, hφ]
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_deriv hg0 hbound b
      ⟨hb, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hle; exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  have hshift0 : X (s₁ - s₂) = X 0 := by
    rcases le_total 0 s₂ with hs2 | hs2
    · simpa [sub_self, ← sub_eq_add_neg] using heq_dir (-1) s₂ hs2
    · simpa [← sub_eq_add_neg, sub_self] using heq_dir 1 (-s₂) (neg_nonneg.2 hs2)
  obtain ⟨k, hk⟩ := hmin (s₁ - s₂) hshift0
  have hx_diff : x₁ 0 - x₂ 0 = (k : ℝ) * (2 * π) := by
    have hs_eq : ω₀⁻¹ * (x₁ 0 - x₂ 0) = (k : ℝ) * T := by simpa [s₁, s₂, mul_sub] using hk
    have hpi : ω₀ * T = 2 * π := by rw [show ω₀ = 2 * π / T from rfl]; field_simp [hT.ne']
    calc x₁ 0 - x₂ 0 = ω₀ * (ω₀⁻¹ * (x₁ 0 - x₂ 0)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hω₀_ne, one_mul]
      _ = (k : ℝ) * (2 * π) := by rw [hs_eq]; linear_combination (k : ℝ) * hpi
  ext i; fin_cases i; change (x₁ 0 : AddCircle (2 * π)) = x₂ 0
  rw [QuotientAddGroup.eq_iff_sub_mem, hx_diff]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨k, zsmul_eq_mul _ _⟩

/-- Single-period Floquet reducibility under a real monodromy logarithm: if `X` is a hyperbolic
$T$-periodic orbit of ${\bf F}$ whose monodromy matrix $\Phi(T)$ admits a real matrix logarithm,
then there exist an injective framing $A : \mathbb{R}^{M-1} \to \mathbb{R}^M$, a real Floquet
exponent matrix $B$ with $\exp(T B) = \Phi(T)$, and a hyperbolic linear operator
$L : \mathbb{R}^{M-1} \to \mathbb{R}^{M-1}$ such that `(floquetNormalFrame F X B A (2π/T), L)`
witnesses `IsNormallyHyperbolicImmersionWith` (and `IsNormallyHyperbolicWith` whenever `e₀` is
injective). -/
theorem floquetreducible_of_mem_range_exp {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M} {T : ℝ}
    (h : IsHyperbolicPeriodicOrbit F X T)
    (hlog : TauCeti.monodromyOp (variationalMatrixPath F X) T 0 ∈
      Set.range (NormedSpace.exp : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin M) (Fin M) ℝ)) :
    let ω : Vec 1 := fun _ ↦ 2 * π / T
    let e₀ : Torus2Pi 1 → Vec M := uncoupledTorusEmbedding (fun _ ↦ M) ω (fun _ ↦ X)
    ∃ (A : Vec (M - 1) →L[ℝ] Vec M) (B : Matrix (Fin M) (Fin M) ℝ)
      (L : Vec (M - 1) →L[ℝ] Vec (M - 1)),
      Function.Injective A ∧
      NormedSpace.exp (T • B) = TauCeti.monodromyOp (variationalMatrixPath F X) T 0 ∧
      let N := floquetNormalFrame F X B A (ω 0)
      IsNormallyHyperbolicImmersionWith F e₀ ω N L ∧
      (Function.Injective e₀ → IsNormallyHyperbolicWith F e₀ ω N L) := by
  intro ω e₀
  have hM1 : 1 ≤ M := h.one_le_dim; have hT := h.1; have hper := h.2.1; have hF := h.2.2.1
  have hX := h.2.2.2.1; have hode := h.2.2.2.2.1; have hv₀_ne := h.2.2.2.2.2.1
  have hA_cont := continuous_variationalMatrixPath (hF.of_le (by simp)) hX.continuous
  have hA_per := periodic_variationalMatrixPath F hper
  set Φ := TauCeti.monodromyOp (variationalMatrixPath F X) T 0
  have hΦ_unit := TauCeti.isUnit_monodromyOp hA_cont T 0
  set S₁ : Submodule ℝ (Vec M) := Submodule.span ℝ {F (X 0)}
  set W : Submodule ℝ (Vec M) := LinearMap.range (Φ.mulVecLin - 1)
  have hcomp : IsCompl S₁ W := h.isCompl_span_range
  have hS₁_ker : S₁ = LinearMap.ker (Φ.mulVecLin - 1) := h.ker_monodromyOp_sub_one_eq_span.symm
  have hfinW : Module.finrank ℝ W = M - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    rw [Module.finrank_fin_fun, finrank_span_singleton hv₀_ne] at hsum; omega
  obtain ⟨M₀, hM₀_sq⟩ := (Matrix.mem_range_exp_iff_exists_sq_of_isUnit hΦ_unit).1 hlog
  have hM₀_comm : M₀ * Φ = Φ * M₀ := by rw [show Φ = M₀ ^ 2 from hM₀_sq, pow_two, mul_assoc]
  have hΦW_inv : ∀ w ∈ W, Φ *ᵥ w ∈ W := fun w ⟨u, hu⟩ ↦
    ⟨Φ *ᵥ u, by rw [← hu]; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]⟩
  have hM₀W_inv : ∀ w ∈ W, M₀ *ᵥ w ∈ W := fun w ⟨u, hu⟩ ↦ ⟨M₀ *ᵥ u, by
    rw [← hu]
    simp only [LinearMap.sub_apply, Matrix.mulVecLin_apply, one_apply_eq_self, Matrix.mulVec_sub]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM₀_comm]⟩
  let eW : Vec (M - 1) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq (Vec (M - 1)) W (by simp [hfinW])
  let A : Vec (M - 1) →L[ℝ] Vec M := (W.subtype.comp eW.toLinearMap).toContinuousLinearMap
  have hA_inj : Function.Injective A := W.injective_subtype.comp eW.injective
  have hA_range : LinearMap.range A.toLinearMap = W := by
    ext v; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eW u).2, fun hv ↦ ⟨eW.symm ⟨v, hv⟩, by simp [A]⟩⟩
  let Φ_end : Module.End ℝ W := Φ.mulVecLin.restrict hΦW_inv
  let M_end : Module.End ℝ W := M₀.mulVecLin.restrict hM₀W_inv
  have hΦ_sq_end : Φ_end = M_end ^ 2 := by
    ext ⟨w, hw⟩ i; change (Φ *ᵥ w) i = (M₀ *ᵥ (M₀ *ᵥ w)) i
    rw [Matrix.mulVec_mulVec, ← pow_two, ← hM₀_sq]
  let Φ_W : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := LinearMap.toMatrix' (eW.symm.conj Φ_end)
  let M_W : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := LinearMap.toMatrix' (eW.symm.conj M_end)
  have hΦ_W_sq : Φ_W = M_W ^ 2 := Matrix.ext_of_mulVec_single fun j ↦ by
    have hM_mul (u : Vec (M - 1)) : M_W *ᵥ u = eW.symm (M_end (eW u)) := by
      change Matrix.toLin' (LinearMap.toMatrix' (eW.symm.conj M_end)) u = _
      rw [Matrix.toLin'_toMatrix']; rfl
    have hΦ_mul (u : Vec (M - 1)) : Φ_W *ᵥ u = eW.symm (Φ_end (eW u)) := by
      change Matrix.toLin' (LinearMap.toMatrix' (eW.symm.conj Φ_end)) u = _
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [pow_two, ← Matrix.mulVec_mulVec, hΦ_mul, hM_mul, hM_mul, eW.apply_symm_apply, hΦ_sq_end,
      pow_two, mul_apply_eq_comp]
  have hM_W_unit : IsUnit M_W := by
    have hM₀_unit : IsUnit M₀ := by rw [hM₀_sq, pow_two, IsUnit.mul_iff] at hΦ_unit; exact hΦ_unit.1
    have hinj : Function.Injective M_end := fun ⟨w₁, _⟩ ⟨w₂, _⟩ hw ↦ Subtype.ext <|
      ((Module.End.isUnit_iff _).1 ((Matrix.isUnit_toLin'_iff).2 hM₀_unit)).1
        (congrArg Subtype.val hw)
    rw [← Matrix.isUnit_toLin'_iff]
    change IsUnit (Matrix.toLin' (LinearMap.toMatrix' (eW.symm.conj M_end)))
    rw [Matrix.toLin'_toMatrix', Module.End.isUnit_iff]
    have hinj' := eW.symm.injective.comp (hinj.comp eW.symm.symm.injective)
    exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩
  obtain ⟨Q_W, hQ_W⟩ := hΦ_W_sq ▸ Matrix.sq_mem_range_exp_of_isUnit hM_W_unit
  let L_mat : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ := T⁻¹ • Q_W
  have hL_mat_exp : NormedSpace.exp (T • L_mat) = Φ_W := by
    dsimp only [L_mat]; rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, hQ_W]
  let L : Vec (M - 1) →L[ℝ] Vec (M - 1) := (Matrix.toLin' L_mat).toContinuousLinearMap
  have hA_Φ_W (u : Vec (M - 1)) : Φ *ᵥ A u = A (Φ_W *ᵥ u) := by
    change Φ *ᵥ (eW u).1 = (eW (Matrix.toLin' (LinearMap.toMatrix' (eW.symm.conj Φ_end)) u)).1
    rw [Matrix.toLin'_toMatrix', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, eW.apply_symm_apply]; rfl
  let eSplit : (S₁ × Vec (M - 1)) ≃ₗ[ℝ] Vec M :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ S₁) eW).trans
      (Submodule.prodEquivOfIsCompl S₁ W hcomp)
  let B_lin : Module.End ℝ (Vec M) :=
    eSplit.conj (LinearMap.prodMap (0 : Module.End ℝ S₁) L.toLinearMap)
  let B : Matrix (Fin M) (Fin M) ℝ := LinearMap.toMatrix' B_lin
  have hB_mulVec (v : Vec M) : B *ᵥ v = B_lin v := by
    change Matrix.toLin' (LinearMap.toMatrix' B_lin) v = B_lin v; rw [Matrix.toLin'_toMatrix']
  have hB_v₀ : B *ᵥ F (X 0) = 0 := by
    rw [hB_mulVec]; let x₀ : S₁ := ⟨F (X 0), Submodule.subset_span (by simp)⟩
    have hx₀ : eSplit (x₀, 0) = F (X 0) := by
      change (S₁.prodEquivOfIsCompl W hcomp) (x₀, eW 0) = F (X 0)
      rw [Submodule.coe_prodEquivOfIsCompl']; simp [x₀]
    rw [← hx₀]; simp [B_lin]
  have hB_A (u : Vec (M - 1)) : B *ᵥ A u = A (L u) := by
    rw [hB_mulVec]
    have hAu : eSplit (0, u) = A u := by
      change (S₁.prodEquivOfIsCompl W hcomp) (0, eW u) = (eW u).1
      rw [Submodule.coe_prodEquivOfIsCompl']; simp
    rw [← hAu]; simp only [B_lin, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply,
      LinearMap.zero_apply, ContinuousLinearMap.coe_coe]
    change (S₁.prodEquivOfIsCompl W hcomp) (0, eW (L u)) = (eW (L u)).1
    rw [Submodule.coe_prodEquivOfIsCompl']; simp
  have hBA_mat (u : Vec (M - 1)) : B *ᵥ A u = A (L_mat *ᵥ u) := by rw [hB_A]; simp [L]
  have hexp_B : NormedSpace.exp (T • B) = Φ := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩ := Submodule.mem_sup.1
      (by rw [hcomp.codisjoint.eq_top]; trivial : (Pi.single j 1 : Vec M) ∈ S₁ ⊔ W)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy₁
    obtain ⟨u, hu⟩ := (hA_range.symm ▸ hy₂ : y₂ ∈ LinearMap.range A.toLinearMap)
    change A u = y₂ at hu
    have hΦ_v₀ := monodromyOp_mulVec_orbit_zero (hF.of_le (by simp)) hper hode
    rw [← hy_sum, ← hu, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, exp_smul_mulVec_of_eq_zero B hB_v₀ T, hΦ_v₀,
      exp_smul_mulVec_of_intertwining B L_mat A hBA_mat u T, hL_mat_exp, hA_Φ_W]
  have hfloq : TauCeti.IsFloquetRepresentation (variationalMatrixPath F X) T
      (TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B) B :=
    TauCeti.isFloquetRepresentation_floquetPeriodicFactor hA_cont hA_per
      (hexp_B.trans (TauCeti.monodromyOp_zero_right (variationalMatrixPath F X) T))
  obtain ⟨hP_per, hP_unit, hP_fac⟩ := (TauCeti.isFloquetRepresentation_iff.1 hfloq)
  let N := floquetNormalFrame F X B A (ω 0)
  have hN_smooth := isSmoothOnTorus_floquetNormalFrame hF hX A hT rfl hP_per
  have he₀_lift : torusLift e₀ = fun x : Vec 1 ↦ X ((ω 0)⁻¹ * x 0) :=
    funext fun x ↦ uncoupledTorusEmbedding_fin_one_torusCoe hT hper (ω 0) rfl x
  have he₀_smooth : IsSmoothOnTorus e₀ := by
    rw [isSmoothOnTorus_def, he₀_lift]
    exact hX.comp (contDiff_const.mul ((ContinuousLinearMap.proj 0 : Vec 1 →L[ℝ] ℝ).contDiff.of_le
      le_top))
  have hω₀_ne : ω 0 ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hT.ne'
  have he₀_deriv (x u : Vec 1) :
      torusDeriv e₀ (torusCoe x) u = (u 0 * (ω 0)⁻¹) • F (X ((ω 0)⁻¹ * x 0)) := by
    let p0 : Vec 1 →L[ℝ] ℝ := (ω 0)⁻¹ • ContinuousLinearMap.proj 0
    rw [torusDeriv_torusCoe, he₀_lift, show (fun y : Vec 1 ↦ X ((ω 0)⁻¹ * y 0)) = X ∘ p0 from rfl,
      ((hode ((ω 0)⁻¹ * x 0)).hasFDerivAt.comp x p0.hasFDerivAt).fderiv]
    simp [p0, smul_smul, mul_comm]
  have hconj : IsSemiConjugate e₀ ω F := fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    rw [torusDirDeriv_eq_torusDeriv_apply ω (he₀_smooth.differentiable (by simp)), he₀_deriv,
      show e₀ (torusCoe x) = X ((ω 0)⁻¹ * x 0) from by
        simpa [torusLift_apply] using congrFun he₀_lift x]
    simp [mul_inv_cancel₀ hω₀_ne]
  have hFt_eq (t : ℝ) :
      F (X t) = TauCeti.dysonSeriesLeft (variationalMatrixPath F X) t *ᵥ F (X 0) := by
    rw [← (hode t).deriv, ← (hode 0).deriv]
    exact deriv_eq_dysonSeriesLeft_mulVec (hF.of_le (by simp)) hode t
  have he₀_imm : IsImmersionOnTorus e₀ := by
    refine ⟨he₀_smooth, fun φ u₁ u₂ hu ↦ ?_⟩
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ; rw [he₀_deriv, he₀_deriv] at hu
    have hsub : ((u₁ 0 - u₂ 0) * (ω 0)⁻¹) • F (X ((ω 0)⁻¹ * x 0)) = 0 := by
      rw [sub_mul, sub_smul, hu, sub_self]
    rcases smul_eq_zero.1 hsub with hsc | hvec
    · ext i; fin_cases i
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsc).resolve_right (inv_ne_zero hω₀_ne))
    · have hinj := ((Module.End.isUnit_iff _).1 ((Matrix.isUnit_toLin'_iff).2
        (TauCeti.isUnit_dysonSeriesLeft hA_cont ((ω 0)⁻¹ * x 0)))).1
      exact absurd (hinj (by simpa [Matrix.toLin'_apply, ← hFt_eq] using hvec)) hv₀_ne
  have htrans : IsTransverseSplitting e₀ N := fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    set t := (ω 0)⁻¹ * x 0; set P := TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B
    have htan_range : LinearMap.range (torusDeriv e₀ (torusCoe x)).toLinearMap =
        Submodule.span ℝ {F (X t)} := by
      ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, he₀_deriv,
        Submodule.mem_span_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨u 0 * (ω 0)⁻¹, hu⟩,
        fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c * ω 0, by simpa [mul_assoc, mul_inv_cancel₀ hω₀_ne] using hc⟩⟩
    have hN_range : LinearMap.range (N (torusCoe x)).toLinearMap = W.map (P t).mulVecLin := by
      rw [show N (torusCoe x) = floquetNormalFrame F X B A (ω 0) (torusCoe x) from rfl,
        floquetNormalFrame_torusCoe A hT rfl hP_per x]
      ext v; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Submodule.mem_map, Matrix.mulVecLin_apply]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨A u, hA_range ▸ ⟨u, rfl⟩, hu⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩; obtain ⟨u, hu⟩ := (hA_range ▸ hw : w ∈ LinearMap.range A.toLinearMap)
      exact ⟨u, congrArg (P t *ᵥ ·) hu⟩
    have htan_map : Submodule.span ℝ {F (X t)} = S₁.map (P t).mulVecLin := by
      have hFt_P : F (X t) = P t *ᵥ F (X 0) := by
        rw [hFt_eq t, hP_fac t, ← Matrix.mulVec_mulVec]
        exact congrArg (P t *ᵥ ·) (exp_smul_mulVec_of_eq_zero B hB_v₀ t)
      rw [hFt_P]
      change Submodule.span ℝ {(P t).mulVecLin (F (X 0))} = Submodule.map (P t).mulVecLin S₁
      rw [← Set.image_singleton, Submodule.map_span]
    rw [htan_range, hN_range, htan_map]
    exact isCompl_map_equiv hcomp (LinearEquiv.ofBijective (P t).mulVecLin
      ((Module.End.isUnit_iff _).1 ((Matrix.isUnit_toLin'_iff).2 (hP_unit t))))
  have hpde : ∀ φ : Torus2Pi 1,
      torusDirDeriv ω N φ + (N φ).comp L = (fderiv ℝ F (e₀ φ)).comp (N φ) := fun φ ↦ by
    obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    set t := (ω 0)⁻¹ * x 0; set P := TauCeti.floquetPeriodicFactor (variationalMatrixPath F X) B
    let p0 : Vec 1 →L[ℝ] ℝ := (ω 0)⁻¹ • ContinuousLinearMap.proj 0
    have hP_comp : HasDerivAt (fun s : ℝ ↦ postCompMatrixCLM A (P s))
        (postCompMatrixCLM A (variationalMatrixPath F X t * P t - P t * B)) t :=
      (postCompMatrixCLM A).hasFDerivAt.comp_hasDerivAt t
        (TauCeti.hasDerivAt_floquetPeriodicFactor hA_cont B t)
    have hdir : torusDirDeriv ω N (torusCoe x) =
        postCompMatrixCLM A (variationalMatrixPath F X t * P t - P t * B) := by
      rw [torusDirDeriv_torusCoe ω (hN_smooth.differentiable (by simp) x),
        show torusLift N = (fun s ↦ postCompMatrixCLM A (P s)) ∘ p0 from
          funext fun y ↦ floquetNormalFrame_torusCoe A hT rfl hP_per y,
        (hP_comp.hasFDerivAt.comp x p0.hasFDerivAt).fderiv]
      simp [p0, inv_smul_smul₀ hω₀_ne]
    have he₀_eq : e₀ (torusCoe x) = X t :=
      uncoupledTorusEmbedding_fin_one_torusCoe hT hper (ω 0) rfl x
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hdir, he₀_eq,
      show N (torusCoe x) = postCompMatrixCLM A (P t) from
        floquetNormalFrame_torusCoe A hT rfl hP_per x]
    change (variationalMatrixPath F X t * P t - P t * B) *ᵥ A u + P t *ᵥ A (L u) =
      fderiv ℝ F (X t) (P t *ᵥ A u)
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB_A,
      variationalMatrixPath_mulVec]; abel
  have hflow := (variationalparametrisation he₀_smooth hconj hN_smooth).2 hpde
  have hL_hyp : IsHyperbolicLinearMap L := by
    rw [isHyperbolicLinearMap_iff_not_isRoot_charpoly]; intro y hy_root
    have hL_cmat : complexifyMatrix L = L_mat.map Complex.ofReal := by
      refine Matrix.ext_of_mulVec_single fun j ↦ ?_
      have hs : (Pi.single j (1 : ℂ) : Fin (M - 1) → ℂ) =
          fun i ↦ ((Pi.single j (1 : ℝ) : Vec (M - 1)) i : ℂ) := by
        ext i; simp only [Pi.single_apply]; split_ifs <;> simp
      rw [hs, ← complexifyCLM_apply, complexifyCLM_ofReal]
      ext i; change ((L_mat *ᵥ Pi.single j 1) i : ℂ) = _; simp [Matrix.mulVec, dotProduct]
    rw [hL_cmat] at hy_root
    obtain ⟨w, hw0, hw_eig⟩ := exists_mulVec_eq_smul_of_isRoot_charpoly hy_root
    have hexp_w := eig_exp_of_eig hw_eig (T : ℂ)
    have hmap_exp : NormedSpace.exp ((T : ℂ) • L_mat.map Complex.ofReal) =
        Φ_W.map Complex.ofReal := by
      rw [show (T : ℂ) • L_mat.map Complex.ofReal = (T • L_mat).map Complex.ofReal from by
        ext i j; simp, ← ofReal_map_exp, hL_mat_exp]
    rw [hmap_exp] at hexp_w
    set lam : ℂ := Complex.exp ((T : ℂ) * (Complex.I * (y : ℂ)))
    have hlam_norm : ‖lam‖ = 1 := by
      dsimp only [lam]
      rw [show (T : ℂ) * (Complex.I * (y : ℂ)) = ((T * y : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    let A_mat : Matrix (Fin M) (Fin (M - 1)) ℝ := LinearMap.toMatrix' A.toLinearMap
    let z : Fin M → ℂ := (A_mat.map Complex.ofReal) *ᵥ w
    have hz0 : z ≠ 0 := fun hz ↦ hw0 <| (matrix_ofReal_mulVec_eq_zero_iff (k := M - 1) (M := M)
      (A := A_mat) (by
        change Function.Injective (Matrix.toLin' A_mat)
        rw [Matrix.toLin'_toMatrix']; exact hA_inj) w).1 hz
    have hA_inter : Φ * A_mat = A_mat * Φ_W := Matrix.ext_of_mulVec_single fun j ↦ by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change Φ *ᵥ (Matrix.toLin' A_mat (Pi.single j 1)) = Matrix.toLin' A_mat (Φ_W *ᵥ Pi.single j 1)
      rw [Matrix.toLin'_toMatrix']; exact hA_Φ_W (Pi.single j 1)
    have hz_eig : (Φ.map Complex.ofReal) *ᵥ z = lam • z := by
      change (Φ.map Complex.ofReal) *ᵥ ((A_mat.map Complex.ofReal) *ᵥ w) = _
      have hm : (Φ.map Complex.ofReal) * (A_mat.map Complex.ofReal) =
          (A_mat.map Complex.ofReal) * (Φ_W.map Complex.ofReal) := by
        have h1 := congrArg (fun M' ↦ M'.map Complex.ofRealHom) hA_inter
        rw [Matrix.map_mul, Matrix.map_mul] at h1; exact h1
      rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, hexp_w, Matrix.mulVec_smul]
    have hlam_eq := h.2.2.2.2.2.2.2 lam (isRoot_charpoly_of_mulVec_eq_smul hz0 hz_eig) hlam_norm
    rw [hlam_eq, one_smul] at hexp_w
    have hkerW : ((1 - Φ_W).map Complex.ofReal) *ᵥ w = 0 := by
      rw [show (1 - Φ_W).map Complex.ofReal = 1 - Φ_W.map Complex.ofReal from by
        ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply]
        split_ifs <;> simp, Matrix.sub_mulVec, Matrix.one_mulVec, hexp_w, sub_self]
    have hinj_sub : Function.Injective (1 - Φ_W).mulVecLin := fun u₁ u₂ hu ↦ by
      have hu0 : (1 - Φ_W) *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hu
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu0
      have hbot : A (u₁ - u₂) ∈ LinearMap.ker (Φ.mulVecLin - 1) ⊓ W :=
        ⟨LinearMap.mem_ker.2 (by
          rw [LinearMap.sub_apply, Matrix.mulVecLin_apply, one_apply_eq_self, hA_Φ_W, ← hu0,
            sub_self]), hA_range ▸ ⟨u₁ - u₂, rfl⟩⟩
      rw [← hS₁_ker, hcomp.disjoint.eq_bot, Submodule.mem_bot] at hbot
      exact sub_eq_zero.1 (hA_inj (hbot.trans (map_zero A).symm))
    exact hw0 ((matrix_ofReal_mulVec_eq_zero_iff hinj_sub w).1 hkerW)
  refine ⟨A, B, L, hA_inj, hexp_B, ⟨⟨hM1, he₀_imm, hconj, hN_smooth, htrans, hflow⟩, hL_hyp⟩,
    fun he₀_inj ↦ ⟨⟨hM1, ⟨he₀_smooth, he₀_inj, he₀_imm.2⟩, hconj, hN_smooth, htrans, hflow⟩,
      hL_hyp⟩⟩

/-- **Unconditional single-period reducibility in dimension `M = 2`.**
In $\mathbb{R}^2$, any hyperbolic periodic orbit has monodromy determinant
$\det \Phi(T) = \exp(\int_0^T \mathrm{tr}\, {\bf F}'(X(s))\,ds) > 0$ and eigenvalue $1$,
hence $\Phi(T) = N^2 \in \mathrm{im}\, \exp$. -/
theorem monodromyOp_mem_range_exp_of_fin_two {F : Vec 2 → Vec 2} {X : ℝ → Vec 2} {T : ℝ}
    (h : IsHyperbolicPeriodicOrbit F X T) :
    TauCeti.monodromyOp (variationalMatrixPath F X) T 0 ∈
      Set.range (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) := by
  have hA_cont := continuous_variationalMatrixPath (h.2.2.1.of_le (by simp)) h.2.2.2.1.continuous
  have hA_per := periodic_variationalMatrixPath F h.2.1
  set Φ := TauCeti.monodromyOp (variationalMatrixPath F X) T 0
  have hΦ_unit := TauCeti.isUnit_monodromyOp hA_cont T 0
  have hdet_pos : 0 < Φ.det := by
    rw [TauCeti.det_monodromyOp_eq_exp_integral_trace hA_cont hA_per 0]; exact Real.exp_pos _
  have heig := monodromyOp_mulVec_orbit_zero (h.2.2.1.of_le (by simp)) h.2.1 h.2.2.2.2.1
  have hdet0 : (1 - Φ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
    ⟨F (X 0), h.2.2.2.2.2.1, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, sub_self]⟩
  have htr : Φ.trace = 1 + Φ.det := by
    have hdet_eq : (1 - Φ).det = 1 - Φ.trace + Φ.det := by
      rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    linarith
  set s : ℝ := Real.sqrt Φ.det
  have hs_sq : s ^ 2 = Φ.det := Real.sq_sqrt hdet_pos.le
  let N : Matrix (Fin 2) (Fin 2) ℝ := (1 + s)⁻¹ • (Φ + s • 1)
  have hN_sq : Φ = N ^ 2 := by
    have hΦ_sq : Φ ^ 2 = (1 + s ^ 2) • Φ - s ^ 2 • 1 := by
      rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, htr, hs_sq]
    have h1s : 1 + s ≠ 0 := by linarith [Real.sqrt_nonneg Φ.det]
    dsimp only [N]
    rw [smul_pow, sq (Φ + s • 1), add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq Φ, hΦ_sq,
      ← sq s]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp [h1s] <;> ring
  exact (Matrix.mem_range_exp_iff_exists_sq_of_isUnit hΦ_unit).2 ⟨N, hN_sq⟩

/-- **Unconditional single-period Floquet reducibility in dimension `M = 2`.** -/
theorem floquetreducible_fin_two {F : Vec 2 → Vec 2} {X : ℝ → Vec 2} {T : ℝ}
    (h : IsHyperbolicPeriodicOrbit F X T) :
    let ω : Vec 1 := fun _ ↦ 2 * π / T
    let e₀ : Torus2Pi 1 → Vec 2 := uncoupledTorusEmbedding (fun _ ↦ 2) ω (fun _ ↦ X)
    ∃ (A : Vec 1 →L[ℝ] Vec 2) (B : Matrix (Fin 2) (Fin 2) ℝ) (L : Vec 1 →L[ℝ] Vec 1),
      Function.Injective A ∧
      NormedSpace.exp (T • B) = TauCeti.monodromyOp (variationalMatrixPath F X) T 0 ∧
      let N := floquetNormalFrame F X B A (ω 0)
      IsNormallyHyperbolicImmersionWith F e₀ ω N L ∧
      (Function.Injective e₀ → IsNormallyHyperbolicWith F e₀ ω N L) :=
  floquetreducible_of_mem_range_exp h (monodromyOp_mem_range_exp_of_fin_two h)

/-- Passing from period `T` to the double-cover period `2 * T` preserves hyperbolicity of a
periodic orbit. -/
theorem IsHyperbolicPeriodicOrbit.double_period {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M}
    {T : ℝ} (h : IsHyperbolicPeriodicOrbit F X T) :
    IsHyperbolicPeriodicOrbit F X (2 * T) := by
  have hA_cont := continuous_variationalMatrixPath (h.2.2.1.of_le (by simp)) h.2.2.2.1.continuous
  have hA_per := periodic_variationalMatrixPath F h.2.1
  set Φ := TauCeti.monodromyOp (variationalMatrixPath F X) T 0
  have hΦ2 : TauCeti.monodromyOp (variationalMatrixPath F X) (2 * T) 0 = Φ ^ 2 := by
    simpa [Φ] using TauCeti.monodromyOp_natCast_mul hA_cont hA_per 2 0
  refine ⟨by linarith [h.1], by simpa [two_mul] using h.2.1.nat_mul 2,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hΦ2]
    set S₁ : Submodule ℝ (Vec M) := Submodule.span ℝ {F (X 0)}
    set W : Submodule ℝ (Vec M) := LinearMap.range (Φ.mulVecLin - 1)
    have hcomp := h.isCompl_span_range
    have heig := monodromyOp_mulVec_orbit_zero (h.2.2.1.of_le (by simp)) h.2.1 h.2.2.2.2.1
    have hS₁_inv : ∀ v ∈ S₁, Φ *ᵥ v ∈ S₁ := fun v hv ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [Matrix.mulVec_smul, heig]; exact S₁.smul_mem c (Submodule.subset_span (by simp))
    have hW_inv : ∀ w ∈ W, Φ *ᵥ w ∈ W := fun w ⟨u, hu⟩ ↦
      ⟨Φ *ᵥ u, by rw [← hu]; simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec]⟩
    let Φ_S₁ : Module.End ℝ S₁ := Φ.mulVecLin.restrict hS₁_inv
    let Φ_W : Module.End ℝ W := Φ.mulVecLin.restrict hW_inv
    have hΦ_S₁ : Φ_S₁ = 1 := LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext <| by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      change Φ *ᵥ (c • F (X 0)) = c • F (X 0); rw [Matrix.mulVec_smul, heig]
    let eSplit := Submodule.prodEquivOfIsCompl S₁ W hcomp
    have hconj : eSplit.symm.conj (Φ ^ 2).mulVecLin = (Φ_S₁ ^ 2).prodMap (Φ_W ^ 2) := by
      apply LinearMap.ext; rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩; apply eSplit.injective
      change eSplit (eSplit.symm ((Φ ^ 2) *ᵥ (eSplit (⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩)))) =
        ((Φ_S₁ ^ 2) ⟨v₁, hv₁⟩).1 + ((Φ_W ^ 2) ⟨v₂, hv₂⟩).1
      rw [eSplit.apply_symm_apply]
      change (Φ ^ 2) *ᵥ (v₁ + v₂) = Φ *ᵥ (Φ *ᵥ v₁) + Φ *ᵥ (Φ *ᵥ v₂)
      rw [Matrix.mulVec_add, pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hchar : (Φ ^ 2).charpoly = (Polynomial.X - 1) * (Φ_W ^ 2).charpoly := by
      rw [← Matrix.charpoly_mulVecLin, ← eSplit.symm.charpoly_conj (Φ ^ 2).mulVecLin, hconj,
        LinearMap.charpoly_prodMap, hΦ_S₁, one_pow, LinearMap.charpoly_one,
        finrank_span_singleton h.2.2.2.2.2.1, pow_one]
    have heval_ne : (Φ_W ^ 2).charpoly.eval 1 ≠ 0 := by
      rw [LinearMap.eval_charpoly, map_one]
      have hfac : (1 - Φ_W ^ 2 : Module.End ℝ W) = (1 - Φ_W) ∘ₗ (1 + Φ_W) := by
        ext ⟨w, hw⟩ i; simp [pow_two]; ring
      rw [hfac, LinearMap.det_comp, mul_ne_zero_iff]; refine ⟨?_, ?_⟩
      · rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]; intro hbot
        obtain ⟨⟨w, hw⟩, hw_ker, hw0⟩ := (Submodule.ne_bot_iff _).1 hbot
        have hΦw : Φ *ᵥ w = w := by
          change (Φ_W ⟨w, hw⟩).1 = w; exact congrArg Subtype.val (sub_eq_zero.1 hw_ker).symm
        have hw_ker' : w ∈ LinearMap.ker (Φ.mulVecLin - 1) := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, one_apply_eq_self,
            hΦw, sub_self]
        rw [h.ker_monodromyOp_sub_one_eq_span] at hw_ker'
        have hbot' : w ∈ S₁ ⊓ W := ⟨hw_ker', hw⟩
        rw [hcomp.disjoint.eq_bot, Submodule.mem_bot] at hbot'; exact hw0 (Subtype.ext hbot')
      · rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot]; intro hbot
        obtain ⟨⟨w, hw⟩, hw_ker, hw0⟩ := (Submodule.ne_bot_iff _).1 hbot
        have hΦw : Φ *ᵥ w = -w := congrArg Subtype.val (eq_neg_of_add_eq_zero_right hw_ker)
        let wC : Fin M → ℂ := fun i ↦ (w i : ℂ)
        have hwC0 : wC ≠ 0 := fun h0 ↦ hw0 (Subtype.ext (funext fun i ↦ by
          simpa [wC] using congrFun h0 i))
        have hwC_eig : (Φ.map Complex.ofReal) *ᵥ wC = (-1 : ℂ) • wC := by
          ext i
          simpa [wC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hΦw i)
        have hneg1 := h.2.2.2.2.2.2.2 (-1)
          (isRoot_charpoly_of_mulVec_eq_smul hwC0 hwC_eig) (by simp)
        norm_num at hneg1
    rintro ⟨q, hq⟩; have hmap := congrArg (Polynomial.map Complex.ofRealHom) hchar
    rw [← Matrix.charpoly_map _ Complex.ofRealHom,
      show (Φ ^ 2).map ⇑Complex.ofRealHom = (Φ ^ 2).map Complex.ofReal from rfl, hq, sq,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one] at hmap
    have hdvd_W : Polynomial.X - 1 ∣ (Φ_W ^ 2).charpoly.map Complex.ofRealHom :=
      (mul_dvd_mul_iff_left (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ))).1
        ⟨q, by simpa [Polynomial.C_1, mul_assoc] using hmap.symm⟩
    have heval_C : ((Φ_W ^ 2).charpoly.map Complex.ofRealHom).eval (Complex.ofRealHom 1) = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_W
        (by simp : (Polynomial.X - 1 : Polynomial ℂ).eval (Complex.ofRealHom 1) = 0)
    rw [Polynomial.eval_map_apply, map_eq_zero] at heval_C; exact heval_ne heval_C
  · intro μ hroot hnorm
    rw [hΦ2, show (Φ ^ 2).map Complex.ofReal = (Φ ^ 2).map ⇑Complex.ofRealHom from rfl,
      Matrix.map_pow] at hroot
    obtain ⟨z, hz0, hz_eig⟩ := exists_mulVec_eq_smul_of_isRoot_charpoly hroot
    have hμ0 : μ ≠ 0 := by intro h0; simp [h0] at hnorm
    let ν : ℂ := Complex.exp (Complex.log μ / 2)
    have hν_sq : ν ^ 2 = μ := by rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hμ0]
    have hν_norm : ‖ν‖ = 1 := by
      have hsq_norm : ‖ν‖ ^ 2 = 1 := by rw [← norm_pow, hν_sq, hnorm]
      nlinarith [norm_nonneg ν]
    let A_C : Matrix (Fin M) (Fin M) ℂ := Φ.map Complex.ofReal
    have hz_eig' : A_C ^ 2 *ᵥ z = μ • z := hz_eig
    let u : Fin M → ℂ := (A_C + ν • 1) *ᵥ z
    have hu0 : (A_C - ν • 1) *ᵥ u = 0 := by
      change (A_C - ν • 1) *ᵥ ((A_C + ν • 1) *ᵥ z) = 0
      rw [Matrix.mulVec_mulVec, show (A_C - ν • 1) * (A_C + ν • 1) = A_C ^ 2 - μ • 1 by
        rw [sub_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, ← pow_two, smul_mul_smul_comm, mul_one, ← sq, hν_sq]; abel,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hz_eig', sub_self]
    by_cases hu : u = 0
    · dsimp only [u] at hu
      have hz_neg : A_C *ᵥ z = (-ν) • z := by
        rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg,
          ← neg_smul] at hu
      have hneg_eq := h.2.2.2.2.2.2.2 (-ν) (isRoot_charpoly_of_mulVec_eq_smul hz0 hz_neg)
        (by simpa using hν_norm)
      calc μ = ν ^ 2 := hν_sq.symm
        _ = (-ν) ^ 2 := by ring
        _ = 1 := by rw [hneg_eq, one_pow]
    · have hu_pos : A_C *ᵥ u = ν • u := by
        rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu0
      have hν_eq := h.2.2.2.2.2.2.2 ν (isRoot_charpoly_of_mulVec_eq_smul hu hu_pos) hν_norm
      rw [← hν_sq, hν_eq, one_pow]

/-- Unconditional double-cover Floquet reducibility in arbitrary dimension: for any $M \ge 1$ and
any hyperbolic $T$-periodic orbit `X` of `F`, passing to the double cover of period $2T$
($\omega_{\mathrm{double}} = \pi / T$) yields a smooth normal framing `N` and hyperbolic operator
`L` witnessing `IsNormallyHyperbolicImmersionWith`. -/
theorem floquetreducible_double_cover {M : ℕ} {F : Vec M → Vec M} {X : ℝ → Vec M} {T : ℝ}
    (h : IsHyperbolicPeriodicOrbit F X T) :
    let ω_double : Vec 1 := fun _ ↦ π / T
    let e₀_double : Torus2Pi 1 → Vec M := uncoupledTorusEmbedding (fun _ ↦ M) ω_double (fun _ ↦ X)
    ∃ (A : Vec (M - 1) →L[ℝ] Vec M) (B : Matrix (Fin M) (Fin M) ℝ)
      (L : Vec (M - 1) →L[ℝ] Vec (M - 1)),
      Function.Injective A ∧
      NormedSpace.exp ((2 * T) • B) = TauCeti.monodromyOp (variationalMatrixPath F X) (2 * T) 0 ∧
      let N := floquetNormalFrame F X B A (ω_double 0)
      IsNormallyHyperbolicImmersionWith F e₀_double ω_double N L ∧
      (Function.Injective e₀_double → IsNormallyHyperbolicWith F e₀_double ω_double N L) := by
  have hA_cont := continuous_variationalMatrixPath (h.2.2.1.of_le (by simp)) h.2.2.2.1.continuous
  have hA_per := periodic_variationalMatrixPath F h.2.1
  have hΦ2_log : TauCeti.monodromyOp (variationalMatrixPath F X) (2 * T) 0 ∈
      Set.range (NormedSpace.exp : Matrix (Fin M) (Fin M) ℝ → Matrix (Fin M) (Fin M) ℝ) := by
    rw [show TauCeti.monodromyOp (variationalMatrixPath F X) (2 * T) 0 =
        (TauCeti.monodromyOp (variationalMatrixPath F X) T 0) ^ 2 by
      simpa using TauCeti.monodromyOp_natCast_mul hA_cont hA_per 2 0]
    exact Matrix.sq_mem_range_exp_of_isUnit (TauCeti.isUnit_monodromyOp hA_cont T 0)
  have hres := floquetreducible_of_mem_range_exp h.double_period hΦ2_log
  dsimp only at hres ⊢
  rw [show (fun _ : Fin 1 ↦ 2 * π / (2 * T)) = (fun _ : Fin 1 ↦ π / T) from by ext _; field_simp,
    show 2 * π / (2 * T) = π / T by field_simp] at hres
  exact hres

/-! ### 3. Genuine 3D counterexample and double-cover repair -/

/-- Smooth cubic polynomial vector field on $\mathbb{R}^3$ whose unit circle in `x₂ = 0` is a
hyperbolic $2\pi$-periodic orbit with monodromy $\mathrm{diag}(-e^{2\pi}, 1, -e^{-2\pi})$,
exhibiting the real-logarithm obstruction to single-period real Floquet reducibility. -/
@[expose]
noncomputable def twistedRingField (x : Vec 3) : Vec 3 :=
  let ρ := (x 0 ^ 2 + x 1 ^ 2 - 1) / 2
  ![-x 1 + ρ * x 0 ^ 2 + x 2 * (x 1 - 1 / 2) * x 0,
    x 0 + ρ * (x 0 * x 1) + x 2 * (x 1 - 1 / 2) * x 1,
    ρ * (x 1 + 1 / 2) - x 2 * x 0]

/-- Unit-circle $2\pi$-periodic orbit $X(t) = (\cos t, \sin t, 0)$ of `twistedRingField`. -/
@[expose]
noncomputable def twistedRingOrbit (t : ℝ) : Vec 3 := ![Real.cos t, Real.sin t, 0]

/-- Embedded invariant circle $e_0 : \mathbb{T}^1 \to \mathbb{R}^3$ tracing `twistedRingOrbit`
at unit frequency $\omega = (1)$. -/
@[expose]
noncomputable def twistedRingEmbedding : Torus2Pi 1 → Vec 3 :=
  uncoupledTorusEmbedding (fun _ ↦ 3) (fun _ ↦ 1) (fun _ ↦ twistedRingOrbit)

private theorem twistedRingOrbit_periodic : Function.Periodic twistedRingOrbit (2 * π) := fun t ↦ by
  ext i; fin_cases i <;> simp [twistedRingOrbit, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem twistedRingOrbit_contDiff : ContDiff ℝ (⊤ : ℕ∞) twistedRingOrbit :=
  contDiff_pi.2 fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos.of_le le_top; exact Real.contDiff_sin.of_le le_top;
      exact contDiff_const]

private theorem twistedRingField_orbit (t : ℝ) :
    twistedRingField (twistedRingOrbit t) = ![-Real.sin t, Real.cos t, 0] := by
  ext i; fin_cases i <;> simp [twistedRingField, twistedRingOrbit]

private theorem twistedRingOrbit_hasDerivAt_vec (t : ℝ) :
    HasDerivAt twistedRingOrbit ![-Real.sin t, Real.cos t, 0] t :=
  hasDerivAt_pi.2 fun i ↦ by
    fin_cases i <;> [exact Real.hasDerivAt_cos t; exact Real.hasDerivAt_sin t;
      exact hasDerivAt_const t (0 : ℝ)]

private theorem twistedRingOrbit_hasDerivAt (t : ℝ) :
    HasDerivAt twistedRingOrbit (twistedRingField (twistedRingOrbit t)) t :=
  (twistedRingField_orbit t).symm ▸ twistedRingOrbit_hasDerivAt_vec t

private theorem twistedRingField_contDiff : ContDiff ℝ (⊤ : ℕ∞) twistedRingField := by
  let p (i : Fin 3) : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (p i) := (p i).contDiff.of_le le_top
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec 3 ↦ (x 0 ^ 2 + x 1 ^ 2 - 1) / 2) :=
    ((((hp 0).pow 2).add ((hp 1).pow 2)).sub contDiff_const).div_const 2
  refine contDiff_pi.2 fun i ↦ ?_; fin_cases i
  · exact ((hp 1).neg.add (hρ.mul ((hp 0).pow 2))).add
      (((hp 2).mul ((hp 1).sub contDiff_const)).mul (hp 0))
  · exact ((hp 0).add (hρ.mul ((hp 0).mul (hp 1)))).add
      (((hp 2).mul ((hp 1).sub contDiff_const)).mul (hp 1))
  · exact (hρ.mul ((hp 1).add contDiff_const)).sub ((hp 2).mul (hp 0))

private theorem ext_vec3 {u v : Vec 3} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) (h₂ : u 2 = v 2) :
    u = v := funext fun i ↦ by fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private theorem variationalMatrixPath_twistedRing_mulVec (t : ℝ) (v : Vec 3) :
    variationalMatrixPath twistedRingField twistedRingOrbit t *ᵥ v =
      ![-v 1 + Real.cos t ^ 2 * (Real.cos t * v 0 + Real.sin t * v 1) +
          (Real.sin t - 1 / 2) * Real.cos t * v 2,
        v 0 + Real.cos t * Real.sin t * (Real.cos t * v 0 + Real.sin t * v 1) +
          (Real.sin t - 1 / 2) * Real.sin t * v 2,
        (Real.sin t + 1 / 2) * (Real.cos t * v 0 + Real.sin t * v 1) - Real.cos t * v 2] := by
  rw [variationalMatrixPath_mulVec]; let x := twistedRingOrbit t
  let p (i : Fin 3) : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp (i : Fin 3) : HasFDerivAt (fun y : Vec 3 ↦ y i) (p i) x := (p i).hasFDerivAt
  have hρ : HasFDerivAt (fun y : Vec 3 ↦ (y 0 ^ 2 + y 1 ^ 2 - 1) / 2)
      (Real.cos t • p 0 + Real.sin t • p 1) x := by
    have hρ₀ := ((((hp 0).pow 2).add ((hp 1).pow 2)).sub_const 1).const_smul (2⁻¹ : ℝ)
    refine (hρ₀.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring)).congr_fderiv
      (by ext w; simp [x, twistedRingOrbit, p]; ring)
  have hρ0 : (x 0 ^ 2 + x 1 ^ 2 - 1) / 2 = 0 := by simp [x, twistedRingOrbit]
  have hx2 : x 2 = 0 := by simp [x, twistedRingOrbit]
  have hf0 : HasFDerivAt (fun y : Vec 3 ↦ twistedRingField y 0) _ x :=
    ((hp 1).fun_neg.fun_add (hρ.fun_mul ((hp 0).pow 2))).fun_add
      (((hp 2).fun_mul ((hp 1).sub_const (1 / 2))).fun_mul (hp 0))
  have hf1 : HasFDerivAt (fun y : Vec 3 ↦ twistedRingField y 1) _ x :=
    ((hp 0).fun_add (hρ.fun_mul ((hp 0).fun_mul (hp 1)))).fun_add
      (((hp 2).fun_mul ((hp 1).sub_const (1 / 2))).fun_mul (hp 1))
  have hf2 : HasFDerivAt (fun y : Vec 3 ↦ twistedRingField y 2) _ x :=
    (hρ.fun_mul ((hp 1).add_const (1 / 2))).fun_sub ((hp 2).fun_mul (hp 0))
  have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Vec 3 ↦ twistedRingField y i) x :=
    fun i ↦ by fin_cases i <;>
      [exact hf0.differentiableAt; exact hf1.differentiableAt; exact hf2.differentiableAt]
  rw [fderiv_pi hd]; refine ext_vec3 ?_ ?_ ?_
  · rw [ContinuousLinearMap.pi_apply, hf0.fderiv]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    rw [hρ0, hx2]; simp only [x, twistedRingOrbit, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [ContinuousLinearMap.pi_apply, hf1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    rw [hρ0, hx2]; simp only [x, twistedRingOrbit, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · rw [ContinuousLinearMap.pi_apply, hf2.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    rw [hρ0, hx2]
    simp only [x, twistedRingOrbit, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private noncomputable def twistedRingFundMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t * Real.cos (t / 2), -Real.sin t, -(Real.cos t * Real.sin (t / 2));
     Real.sin t * Real.cos (t / 2),  Real.cos t, -(Real.sin t * Real.sin (t / 2));
     Real.sin (t / 2),              0,            Real.cos (t / 2)] *
    Matrix.diagonal ![Real.exp t, 1, Real.exp (-t)]

private theorem hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ, f₂ τ]) ![d₀, d₁, d₂] s :=
  hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private theorem dysonSeriesLeft_twistedRing (t : ℝ) :
    TauCeti.dysonSeriesLeft (variationalMatrixPath twistedRingField twistedRingOrbit) t =
      twistedRingFundMat t := by
  have hA_cont := continuous_variationalMatrixPath (twistedRingField_contDiff.of_le (by simp))
    twistedRingOrbit_contDiff.continuous
  have h0 : twistedRingFundMat 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twistedRingFundMat, Matrix.mul_apply, Fin.sum_univ_three]
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  have hcol : ∀ s, HasDerivAt (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single j 1)
      (variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
        (twistedRingFundMat s *ᵥ Pi.single j 1)) s := fun s ↦ by
    have hcs := Real.cos_sq_add_sin_sq s
    have hsub_cos := (Real.cos_sub s (s / 2)).symm
    rw [show s - s / 2 = s / 2 by ring] at hsub_cos
    have hsub_sin := (Real.sin_sub s (s / 2)).symm
    rw [show s - s / 2 = s / 2 by ring] at hsub_sin
    have hc := Real.hasDerivAt_cos s; have hs := Real.hasDerivAt_sin s
    have hα : HasDerivAt (fun τ ↦ Real.cos (τ / 2)) (-(1 / 2 * Real.sin (s / 2))) s := by
      simpa [Function.comp_def, mul_comm, neg_mul] using
        (Real.hasDerivAt_cos (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    have hβ : HasDerivAt (fun τ ↦ Real.sin (τ / 2)) (1 / 2 * Real.cos (s / 2)) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (s / 2)).comp s ((hasDerivAt_id s).div_const 2)
    have he := Real.hasDerivAt_exp s
    have hne : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
    fin_cases j
    · change HasDerivAt (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 0 1)
        (variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
          (twistedRingFundMat s *ᵥ Pi.single 0 1)) s
      have hvec : (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 0 1) = fun τ ↦
          ![Real.exp τ * (Real.cos τ * Real.cos (τ / 2)),
            Real.exp τ * (Real.sin τ * Real.cos (τ / 2)),
            Real.exp τ * Real.sin (τ / 2)] := funext fun τ ↦ by
        ext i; fin_cases i <;>
          simp [twistedRingFundMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [hvec, variationalMatrixPath_twistedRing_mulVec, congrFun hvec s]
      refine (hasDerivAt_vec3 (he.fun_mul (hc.fun_mul hα)) (he.fun_mul (hs.fun_mul hα))
        (he.fun_mul hβ)).congr_deriv (ext_vec3 ?_ ?_ ?_) <;> dsimp
      · linear_combination -Real.exp s * Real.cos s ^ 2 * Real.cos (s / 2) * hcs -
          Real.exp s * Real.cos s * hsub_cos
      · linear_combination -Real.exp s * Real.cos s * Real.sin s * Real.cos (s / 2) * hcs -
          Real.exp s * Real.sin s * hsub_cos
      · linear_combination -Real.exp s * (Real.sin s + 1 / 2) * Real.cos (s / 2) * hcs -
          Real.exp s * hsub_sin
    · change HasDerivAt (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 1 1)
        (variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
          (twistedRingFundMat s *ᵥ Pi.single 1 1)) s
      have hvec : (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 1 1) = fun τ ↦
          ![-Real.sin τ, Real.cos τ, 0] := funext fun τ ↦ by
        ext i; fin_cases i <;>
          simp [twistedRingFundMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec, variationalMatrixPath_twistedRing_mulVec, congrFun hvec s]
      refine (hasDerivAt_vec3 hs.neg hc (hasDerivAt_const s 0)).congr_deriv (ext_vec3 ?_ ?_ ?_) <;>
        dsimp <;> ring
    · change HasDerivAt (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 2 1)
        (variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
          (twistedRingFundMat s *ᵥ Pi.single 2 1)) s
      have hvec : (fun τ ↦ twistedRingFundMat τ *ᵥ Pi.single 2 1) = fun τ ↦
          ![-(Real.exp (-τ) * (Real.cos τ * Real.sin (τ / 2))),
            -(Real.exp (-τ) * (Real.sin τ * Real.sin (τ / 2))),
            Real.exp (-τ) * Real.cos (τ / 2)] := funext fun τ ↦ by
        ext i; fin_cases i <;>
          simp [twistedRingFundMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      rw [hvec, variationalMatrixPath_twistedRing_mulVec, congrFun hvec s]
      refine (hasDerivAt_vec3 (hne.fun_mul (hc.fun_mul hβ)).neg
        (hne.fun_mul (hs.fun_mul hβ)).neg (hne.fun_mul hα)).congr_deriv (ext_vec3 ?_ ?_ ?_) <;>
        dsimp
      · linear_combination Real.exp (-s) * Real.cos s ^ 2 * Real.sin (s / 2) * hcs -
          Real.exp (-s) * Real.cos s * hsub_sin
      · linear_combination Real.exp (-s) * Real.cos s * Real.sin s * Real.sin (s / 2) * hcs -
          Real.exp (-s) * Real.sin s * hsub_sin
      · linear_combination Real.exp (-s) * (Real.sin s + 1 / 2) * Real.sin (s / 2) * hcs +
          Real.exp (-s) * hsub_cos
  have huniq := TauCeti.eq_dysonSeriesLeft_mulVec hA_cont hcol t
  rw [h0, Matrix.one_mulVec] at huniq; exact huniq.symm

private theorem monodromyOp_twistedRing :
    TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit) (2 * π) 0 =
      Matrix.diagonal ![-Real.exp (2 * π), 1, -Real.exp (-2 * π)] := by
  rw [TauCeti.monodromyOp_zero_right, dysonSeriesLeft_twistedRing]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [twistedRingFundMat, Matrix.mul_apply, Fin.sum_univ_three, show (2 * π) / 2 = π by ring]

/-- `twistedRingOrbit` is a hyperbolic $2\pi$-periodic orbit of `twistedRingField` and
`twistedRingEmbedding` is a smooth embedding of `Torus2Pi 1` into $\mathbb{R}^3$. -/
theorem twistedRingOrbit_isHyperbolicPeriodicOrbit :
    IsHyperbolicPeriodicOrbit twistedRingField twistedRingOrbit (2 * π) ∧
      IsEmbeddingOnTorus twistedRingEmbedding := by
  have hΦ := monodromyOp_twistedRing
  have hdiag : (Matrix.diagonal ![-Real.exp (2 * π), 1, -Real.exp (-2 * π)]).map Complex.ofReal =
      Matrix.diagonal ![(-Real.exp (2 * π) : ℂ), 1, (-Real.exp (-2 * π) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hchar : ((TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit)
      (2 * π) 0).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (-Real.exp (2 * π) : ℂ)) *
        (Polynomial.X - Polynomial.C (1 : ℂ)) *
        (Polynomial.X - Polynomial.C (-Real.exp (-2 * π) : ℂ)) := by
    rw [hΦ, hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_assoc]
  have hhyp : IsHyperbolicPeriodicOrbit twistedRingField twistedRingOrbit (2 * π) := by
    refine ⟨Real.two_pi_pos, twistedRingOrbit_periodic, twistedRingField_contDiff,
      twistedRingOrbit_contDiff, twistedRingOrbit_hasDerivAt, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 1; simp [twistedRingField, twistedRingOrbit] at this
    · rw [hchar]; rintro ⟨q, hq⟩
      have hdvd : Polynomial.X - Polynomial.C (1 : ℂ) ∣
          (Polynomial.X - Polynomial.C (-Real.exp (2 * π) : ℂ)) *
            (Polynomial.X - Polynomial.C (-Real.exp (-2 * π) : ℂ)) :=
        ⟨q, mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) (by linear_combination hq)⟩
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
        (by simp : Polynomial.eval (1 : ℂ) (Polynomial.X - Polynomial.C 1) = 0)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_neg_eq_add, mul_eq_zero] at hev
      rcases hev with hev1 | hev1 <;> have hr := congrArg Complex.re hev1 <;>
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hr <;>
        linarith [Real.exp_pos (2 * π), Real.exp_pos (-2 * π)]
    · intro μ hroot hnorm
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, mul_eq_zero] at hroot
      rcases hroot with (hμ | hμ) | hμ
      · rw [sub_eq_zero.1 hμ, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
        linarith [Real.one_lt_exp_iff.2 Real.two_pi_pos]
      · exact sub_eq_zero.1 hμ
      · rw [sub_eq_zero.1 hμ, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le] at hnorm
        linarith [Real.exp_lt_one_iff.2 (by linarith [Real.two_pi_pos] : -2 * π < 0)]
  refine ⟨hhyp, ?_, ?_, ?_⟩
  · exact isSmoothOnTorus_uncoupledTorusEmbedding (fun _ ↦ 3) (T := fun _ ↦ 2 * π)
      (fun _ ↦ Real.two_pi_pos) (fun _ ↦ twistedRingOrbit_periodic)
      (fun _ ↦ (div_self Real.two_pi_pos.ne').symm) (fun _ ↦ twistedRingOrbit_contDiff)
  · change Function.Injective
      (uncoupledTorusEmbedding (fun _ ↦ 3) (fun _ ↦ (1 : ℝ)) (fun _ ↦ twistedRingOrbit))
    rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ 2 * π / (2 * π) from
      funext fun _ ↦ (div_self Real.two_pi_pos.ne').symm]
    refine injective_uncoupledTorusEmbedding_of_minimalPeriod Real.two_pi_pos
      twistedRingOrbit_periodic (twistedRingField_contDiff.of_le (by simp))
      twistedRingOrbit_contDiff.continuous twistedRingOrbit_hasDerivAt fun s hs ↦ ?_
    have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((0 : ℝ) * Complex.I) := by
      simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show Real.cos s = 1 by simpa [twistedRingOrbit] using congrFun hs 0,
        show Real.sin s = 0 by simpa [twistedRingOrbit] using congrFun hs 1]
      simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    exact ⟨k, by simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk⟩
  · intro φ u₁ u₂ hu; obtain ⟨x, rfl⟩ := surjective_torusCoe φ
    have hder (u : Vec 1) : torusDeriv twistedRingEmbedding (torusCoe x) u =
        u 0 • ![-Real.sin (x 0), Real.cos (x 0), 0] := by
      let p0 : Vec 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have hlift : torusLift twistedRingEmbedding = fun y : Vec 1 ↦ twistedRingOrbit (y 0) :=
        funext fun y ↦ (uncoupledTorusEmbedding_fin_one_torusCoe Real.two_pi_pos
          twistedRingOrbit_periodic 1 (div_self Real.two_pi_pos.ne').symm y).trans
          (congrArg twistedRingOrbit (by simp))
      rw [torusDeriv_torusCoe, hlift,
        show (fun y : Vec 1 ↦ twistedRingOrbit (y 0)) = twistedRingOrbit ∘ p0 from rfl,
        ((twistedRingOrbit_hasDerivAt_vec (x 0)).hasFDerivAt.comp x p0.hasFDerivAt).fderiv]
      simp [p0]
    rw [hder, hder] at hu; have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu0 : u₁ 0 = u₂ 0 := by
      linear_combination -(u₁ 0 - u₂ 0) * Real.cos_sq_add_sin_sq (x 0) -
        Real.sin (x 0) * h0 + Real.cos (x 0) * h1
    ext i; fin_cases i; exact hu0

/-- The monodromy matrix $\Phi(2\pi) = \mathrm{diag}(-e^{2\pi}, 1, -e^{-2\pi})$ of
`twistedRingOrbit` has no real matrix logarithm. -/
theorem twistedRing_monodromy_notMem_range_exp :
    TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit) (2 * π) 0 ∉
      Set.range (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [monodromyOp_twistedRing]
  set d : Fin 3 → ℝ := ![-Real.exp (2 * π), 1, -Real.exp (-2 * π)]
  have hunit : IsUnit (Matrix.diagonal d) := (Matrix.isUnit_iff_isUnit_det _).2 <| by
    rw [Matrix.det_diagonal, Fin.prod_univ_three,
      show d 0 * d 1 * d 2 = 1 by
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_one, neg_mul, mul_neg, neg_neg]
        rw [← Real.exp_add]; norm_num]
    exact isUnit_one
  rw [Matrix.mem_range_exp_iff_exists_sq_of_isUnit hunit]; rintro ⟨N, hN⟩
  have hcomm : N * Matrix.diagonal d = Matrix.diagonal d * N := by rw [hN, pow_two, mul_assoc]
  have hlt : Real.exp (-2 * π) < Real.exp (2 * π) :=
    Real.exp_lt_exp.2 (by linarith [Real.two_pi_pos])
  have h01 : N 0 1 = 0 := mul_right_cancel₀ (by linarith [Real.exp_pos (2 * π)] :
      (1 : ℝ) - (-Real.exp (2 * π)) ≠ 0) (by
    have h := congrFun (congrFun hcomm 0) 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, d, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h; linarith)
  have h02 : N 0 2 = 0 := mul_right_cancel₀ (by linarith :
      -Real.exp (-2 * π) - (-Real.exp (2 * π)) ≠ 0) (by
    have h := congrFun (congrFun hcomm 0) 2
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, d, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h; linarith)
  have h00 := congrFun (congrFun hN 0) 0
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply_eq, h01, h02] at h00
  simp only [d, Matrix.cons_val_zero, zero_mul, add_zero] at h00
  nlinarith [sq_nonneg (N 0 0), Real.exp_pos (2 * π)]

/-- `twistedRingEmbedding` is **not** single-period reducible for `twistedRingField` with
frequency $\omega = (1)$, demonstrating that a real monodromy logarithm or double cover is
necessary for real Floquet reducibility. -/
theorem twistedRing_not_isReducibleTorus :
    ¬ IsReducibleTorus twistedRingField twistedRingEmbedding (fun _ ↦ 1) := by
  rintro ⟨N, L, _, hemb, hconj, hN_smooth, htrans, hflow⟩; let ω : Vec 1 := fun _ ↦ 1
  let ePair : (Vec 1 × Vec 2) ≃ₗ[ℝ] Vec 3 :=
    { toFun := fun ⟨u, v⟩ ↦ ![u 0, v 0, v 1]
      invFun := fun z ↦ (fun _ ↦ z 0, ![z 1, z 2])
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨u, v⟩ ↦ by ext1 <;> ext i <;> fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp }
  let M_lin (t : ℝ) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := fun z ↦ let p := ePair.symm z
        torusDeriv twistedRingEmbedding (torusCoe (fun _ ↦ t)) p.1 +
          N (torusCoe (fun _ ↦ t)) (NormedSpace.exp (t • L) p.2)
      map_add' := fun z₁ z₂ ↦ by simp only [map_add, Prod.fst_add, Prod.snd_add]; abel
      map_smul' := fun c z ↦ by
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add] }
  have hM_app (t : ℝ) (z : Vec 3) : M_lin t z =
      torusDeriv twistedRingEmbedding (torusCoe (fun _ ↦ t)) (ePair.symm z).1 +
        N (torusCoe (fun _ ↦ t)) (NormedSpace.exp (t • L) (ePair.symm z).2) := rfl
  let M_mat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' (M_lin t)
  have hM_mulVec (t : ℝ) (z : Vec 3) : M_mat t *ᵥ z = M_lin t z := by
    change Matrix.toLin' (LinearMap.toMatrix' (M_lin t)) z = M_lin t z; rw [Matrix.toLin'_toMatrix']
  let C : Matrix (Fin 3) (Fin 3) ℝ := M_mat 0
  have hC_unit : IsUnit C := by
    rw [← Matrix.isUnit_toLin'_iff]
    change IsUnit (Matrix.toLin' (LinearMap.toMatrix' (M_lin 0)))
    rw [Matrix.toLin'_toMatrix', Module.End.isUnit_iff]
    have huniq := (isTransverseSplitting_iff_existsUnique (by decide : 1 ≤ 3)
      twistedRingEmbedding N).1 htrans 0
    have h0 (x : Vec 3) : torusDeriv twistedRingEmbedding 0 (ePair.symm x).1 +
        N 0 (ePair.symm x).2 = M_lin 0 x := by
      rw [hM_app, ← torusCoe_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]; rfl
    refine ⟨fun z₁ z₂ hz ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨_, _, hU⟩ := huniq (M_lin 0 z₁)
      exact ePair.symm.injective ((hU _ (h0 z₁)).trans (hU _ ((h0 z₂).trans hz.symm)).symm)
    · obtain ⟨⟨u, v⟩, huv, _⟩ := huniq y; refine ⟨ePair (u, v), ?_⟩
      rw [← h0, ePair.symm_apply_apply]; exact huv
  have hA_cont := continuous_variationalMatrixPath (twistedRingField_contDiff.of_le (by simp))
    twistedRingOrbit_contDiff.continuous
  have hΨ_col : ∀ j : Fin 3, ∀ s : ℝ, HasDerivAt (fun τ ↦ (M_mat τ * C⁻¹) *ᵥ Pi.single j 1)
      (variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
        ((M_mat s * C⁻¹) *ᵥ Pi.single j 1)) s := fun j s ↦ by
    let z := C⁻¹ *ᵥ Pi.single j 1; let u₀ := (ePair.symm z).1; let v₀ := (ePair.symm z).2
    have hvec : (fun τ ↦ (M_mat τ * C⁻¹) *ᵥ Pi.single j 1) = fun τ ↦
        torusDeriv twistedRingEmbedding (0 + torusCoe (τ • ω)) u₀ +
          N (0 + torusCoe (τ • ω)) (NormedSpace.exp (τ • L) v₀) := funext fun τ ↦ by
      rw [← Matrix.mulVec_mulVec, hM_mulVec,
        show 0 + torusCoe (τ • ω) = torusCoe (fun _ ↦ τ) by ext i; simp [ω, torusCoe_apply]]; rfl
    have htan := (ContinuousLinearMap.snd ℝ (Vec 3) (Vec 3)).hasFDerivAt.comp_hasDerivAt s
      (tangentembedding (hemb.1.of_le (by simp))
        (twistedRingField_contDiff.differentiable (by simp)) hconj 0 u₀ s)
    have hu_ode : ∀ t : ℝ, HasDerivAt (fun τ ↦ NormedSpace.exp (τ • L) v₀)
        (L (NormedSpace.exp (t • L) v₀)) t := fun t ↦
      ((hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v₀)).congr_deriv (by simp)
    have hnorm := (ContinuousLinearMap.snd ℝ (Vec 3) (Vec 3)).hasFDerivAt.comp_hasDerivAt s
      (hflow 0 (fun τ ↦ NormedSpace.exp (τ • L) v₀) hu_ode s)
    have he₀_at : twistedRingEmbedding (0 + torusCoe (s • ω)) = twistedRingOrbit s := by
      rw [show 0 + torusCoe (s • ω) = torusCoe (fun _ ↦ s) by ext i; simp [ω, torusCoe_apply]]
      exact (uncoupledTorusEmbedding_fin_one_torusCoe Real.two_pi_pos
        twistedRingOrbit_periodic 1 (div_self Real.two_pi_pos.ne').symm (fun _ ↦ s)).trans
        (congrArg twistedRingOrbit (by simp))
    rw [hvec, congrFun hvec s]; refine (htan.add hnorm).congr_deriv ?_
    change fderiv ℝ twistedRingField (twistedRingEmbedding (0 + torusCoe (s • ω)))
        (torusDeriv twistedRingEmbedding (0 + torusCoe (s • ω)) u₀) +
      fderiv ℝ twistedRingField (twistedRingEmbedding (0 + torusCoe (s • ω)))
        (N (0 + torusCoe (s • ω)) (NormedSpace.exp (s • L) v₀)) =
      variationalMatrixPath twistedRingField twistedRingOrbit s *ᵥ
        (torusDeriv twistedRingEmbedding (0 + torusCoe (s • ω)) u₀ +
          N (0 + torusCoe (s • ω)) (NormedSpace.exp (s • L) v₀))
    rw [he₀_at, ← map_add, variationalMatrixPath_mulVec]
  have hΨ_eq : M_mat (2 * π) * C⁻¹ =
      TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit) (2 * π) 0 := by
    rw [TauCeti.monodromyOp_zero_right]; refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    have huniq := TauCeti.eq_dysonSeriesLeft_mulVec hA_cont (hΨ_col j) (2 * π)
    have h0 : (M_mat 0 * C⁻¹) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      change (C * C⁻¹) *ᵥ Pi.single j 1 = Pi.single j 1
      rw [Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).1 hC_unit), Matrix.one_mulVec]
    rwa [h0] at huniq
  let B_pair : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix' (ePair.conj (LinearMap.prodMap (0 : Module.End ℝ (Vec 1)) L.toLinearMap))
  have hB_exp (z : Vec 3) : NormedSpace.exp ((2 * π) • B_pair) *ᵥ z =
      ePair ((ePair.symm z).1, NormedSpace.exp ((2 * π) • L) (ePair.symm z).2) := by
    let x : ℝ → Vec 3 := fun t ↦ ePair ((ePair.symm z).1, NormedSpace.exp (t • L) (ePair.symm z).2)
    have hx : ∀ t, HasDerivAt x (B_pair *ᵥ x t) t := fun t ↦ by
      have hpair : HasDerivAt
          (fun τ ↦ ((ePair.symm z).1, NormedSpace.exp (τ • L) (ePair.symm z).2))
          (0, L (NormedSpace.exp (t • L) (ePair.symm z).2)) t :=
        (hasDerivAt_const t (ePair.symm z).1).prodMk
          (((hasDerivAt_exp_smul_const' L t).clm_apply
            (hasDerivAt_const t (ePair.symm z).2)).congr_deriv (by simp))
      refine (ePair.toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        hpair).congr_deriv ?_
      change ePair (0, L (NormedSpace.exp (t • L) (ePair.symm z).2)) =
        Matrix.toLin' (LinearMap.toMatrix' _) (ePair _)
      rw [Matrix.toLin'_toMatrix']; simp [ePair.conj_apply]
    have hy := hasDerivAt_exp_smul_mulVec B_pair z
    have hx0 := TauCeti.eq_dysonSeriesLeft_mulVec (A := fun _ ↦ B_pair) continuous_const hx (2 * π)
    have hy0 := TauCeti.eq_dysonSeriesLeft_mulVec (A := fun _ ↦ B_pair) continuous_const hy (2 * π)
    rw [show x 0 = NormedSpace.exp ((0 : ℝ) • B_pair) *ᵥ z by simp [x]] at hx0
    exact hy0.trans hx0.symm
  have hM2pi : M_mat (2 * π) = C * NormedSpace.exp ((2 * π) • B_pair) := by
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, hB_exp, hM_mulVec, hM_mulVec]
    have h2pi : torusCoe (fun _ : Fin 1 ↦ 2 * π) = (0 : Torus2Pi 1) := by
      ext i; simp only [torusCoe_apply, Pi.zero_apply]
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨1, by simp⟩
    rw [hM_app, hM_app, h2pi, ← torusCoe_zero, ePair.symm_apply_apply, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]; rfl
  exact twistedRing_monodromy_notMem_range_exp ⟨C * ((2 * π) • B_pair) * C⁻¹, by
    rw [Matrix.exp_conj C ((2 * π) • B_pair) hC_unit, ← hM2pi, hΨ_eq]⟩

/-- Passing `twistedRingOrbit` to its double cover of period `4 * π` (`ω_double = 1 / 2`) yields
an unconditional normally hyperbolic reducible immersion. -/
theorem twistedRing_double_cover_reducible :
    let ω_double : Vec 1 := fun _ ↦ 1 / 2
    let e₀_double : Torus2Pi 1 → Vec 3 :=
      uncoupledTorusEmbedding (fun _ ↦ 3) ω_double (fun _ ↦ twistedRingOrbit)
    ∃ (A : Vec 2 →L[ℝ] Vec 3) (B : Matrix (Fin 3) (Fin 3) ℝ) (L : Vec 2 →L[ℝ] Vec 2),
      Function.Injective A ∧
      NormedSpace.exp ((4 * π) • B) =
        TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit)
          (4 * π) 0 ∧
      IsNormallyHyperbolicImmersionWith twistedRingField e₀_double ω_double
        (floquetNormalFrame twistedRingField twistedRingOrbit B A (ω_double 0)) L := by
  have hres := floquetreducible_double_cover twistedRingOrbit_isHyperbolicPeriodicOrbit.1
  dsimp only at hres ⊢
  rw [show (fun _ : Fin 1 ↦ π / (2 * π)) = (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) from by
    ext _; field_simp [Real.pi_ne_zero],
    show π / (2 * π) = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero],
    show 2 * (2 * π) = 4 * π by ring] at hres
  rcases hres with ⟨A, B, L, hA, hB, hNH, _⟩; exact ⟨A, B, L, hA, hB, hNH⟩

/-- `twistedRingOrbit` is a hyperbolic $2\pi$-periodic orbit of `twistedRingField` embedded by
`twistedRingEmbedding` whose single-period monodromy has no real logarithm and which is not
single-period reducible, whereas its $4\pi$-periodic double cover is a normally hyperbolic
reducible immersion. -/
theorem floquetreducible_counterexample :
    IsHyperbolicPeriodicOrbit twistedRingField twistedRingOrbit (2 * π) ∧
    IsEmbeddingOnTorus twistedRingEmbedding ∧
    TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit) (2 * π) 0 ∉
      Set.range (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) ∧
    ¬ IsReducibleTorus twistedRingField twistedRingEmbedding (fun _ ↦ 1) ∧
    let ω_double : Vec 1 := fun _ ↦ 1 / 2
    let e₀_double : Torus2Pi 1 → Vec 3 :=
      uncoupledTorusEmbedding (fun _ ↦ 3) ω_double (fun _ ↦ twistedRingOrbit)
    ∃ (A : Vec 2 →L[ℝ] Vec 3) (B : Matrix (Fin 3) (Fin 3) ℝ) (L : Vec 2 →L[ℝ] Vec 2),
      Function.Injective A ∧
      NormedSpace.exp ((4 * π) • B) =
        TauCeti.monodromyOp (variationalMatrixPath twistedRingField twistedRingOrbit)
          (4 * π) 0 ∧
      IsNormallyHyperbolicImmersionWith twistedRingField e₀_double ω_double
        (floquetNormalFrame twistedRingField twistedRingOrbit B A (ω_double 0)) L :=
  ⟨twistedRingOrbit_isHyperbolicPeriodicOrbit.1, twistedRingOrbit_isHyperbolicPeriodicOrbit.2,
    twistedRing_monodromy_notMem_range_exp, twistedRing_not_isReducibleTorus,
    twistedRing_double_cover_reducible⟩

end Papers.arxiv_2306_03320

end
