# Contraction Analysis of Time-Varying DAE Systems via Auxiliary ODE Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hao Yin, Bayu Jayawardhana, and Stephan Trenn, *Contraction analysis of time-varying DAE systems via auxiliary ODE systems* (`arXiv:2312.06180v1`, `ieeecolor.tex` lines 1–1299 up to `\end{document}`), written under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Formalization Notes

This section records mathematical discrepancies and explicit hypothesis clarifications identified in the compiled LaTeX source of Hao Yin, Bayu Jayawardhana, and Stephan Trenn, *Contraction analysis of time-varying DAE systems via auxiliary ODE systems*, `arXiv:2312.06180v1` (`ieeecolor.tex`, lines 1–1299 up to `\end{document}`), together with formal counterexamples and adjusted formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Proposition III.1 (`ieeecolor.tex:232–234, 468–552`) and Reduced-System Bound (Eq. (6), `ieeecolor.tex:557–558`)

- **Compiled statement (`arXiv:2312.06180v1`)**: Proposition III.1 asserts unconditionally that a time-varying index-1 DAE system is contracting if and only if its variational DAE system is UGES. Eq. (27) bounds `‖(ŵ(t) - w(t), ẑ(t) - z(t))‖_p ≤ c e^{-α t} ‖ŵ₀ - w₀‖_p ≤ c e^{-α t} ‖(ŵ₀ - w₀, z₀(ŵ₀) - z₀(w₀))‖_p`, and lines 557–558 assert that variational exponential stability implies `‖ξ(t)‖ ≤ c e^{-α t} ‖ξ₀‖`.
- **Note**: In the `UGES ⇒ Contracting` direction, the state-transition bound Eq. (25) uses initial variational norm `‖(ξ₀, ν₀)‖_p`, where `ν₀ = -(∂g/∂z(t₀, w₀, z₀))⁻¹ (∂g/∂w(t₀, w₀, z₀)) ξ₀`. When the initial algebraic sensitivity `(∂g/∂z)⁻¹(∂g/∂w)` at `t₀` is unbounded as `w₀` varies over `ℝⁿ`, the operator `col(ξ₀, -(∂g/∂z)⁻¹(∂g/∂w) ξ₀)` cannot be bounded uniformly by `‖ξ₀‖`, and the variational UGES constant fails to yield a uniform global contraction prefactor for `‖(ŵ(t) - w(t), ẑ(t) - z(t))‖_p / ‖(ŵ(t₀) - w(t₀), ẑ(t₀) - z(t₀))‖_p`. Similarly, lines 557–558 omit the initial sensitivity factor relating `‖(ξ₀, ν₀)‖_p` to `‖ξ₀‖_p`.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2312_06180.prop1CounterexampleDAE` (an explicit $C^\infty$, globally index-1 system with global unique flow proved in `contDiff_prop1CounterexampleDAE`, `isIndexOne_prop1CounterexampleDAE`, `exists_isSolution_prop1CounterexampleDAE`) has variationally UGES dynamics (`isVariationalUGES_prop1CounterexampleDAE`), yet is not globally contracting at `t₀ = 0` (`not_isContracting_prop1CounterexampleDAE`).
- **Repair (`VariationalEquivalence.lean`)**: Adding a uniform initial algebraic sensitivity bound `‖(∂g/∂z(t₀, w₀, ψ(t₀, w₀)))⁻¹ (∂g/∂w(t₀, w₀, ψ(t₀, w₀)))‖_p ≤ K₀` (or uniform Lipschitz continuity of `w₀ ↦ ψ(t₀, w₀)`) yields a sharp contraction constant `c (1 + K₀)` in `TimeVaryingDAE.isContractingOn_of_isVariationalUGES`, `TimeVaryingDAE.isContracting_of_isVariationalUGES`, and the equivalence `TimeVaryingDAE.isContracting_iff_isVariationalUGES`, as well as prefactor `c (1 + K₀)` in `TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES`.

---

### 2. Total Time Derivative of `∂g/∂z` in Auxiliary ODE (Eq. (28), `ieeecolor.tex:596`)

- **Compiled formula (`arXiv:2312.06180v1`)**: Line 596 displays
  $$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial g}{\partial z}\right) = \frac{\partial^2 g}{\partial z \partial t} + \frac{\partial^2 g}{\partial w \partial z} f + \frac{\partial^2 g}{\partial z^2} \left[\frac{\partial g}{\partial z}\right]^{-1}\left(\frac{\partial g}{\partial t} - \frac{\partial g}{\partial w} f\right).$$
- **Note**: Differentiating `g(t, w(t), z(t)) = 0` along a solution gives `g_t + g_w f + g_z ż = 0`, so `ż = -g_z⁻¹(g_t + g_w f)`. Substituting `ż` into the total derivative of `g_z(t, w(t), z(t))` yields `- g_{zz} g_z⁻¹ (g_t + g_w f)` rather than `+ g_{zz} g_z⁻¹ (g_t - g_w f)` (both the outer sign and the inner sign on `g_w f` are inverted; note that `d/dt(∂g/∂w)` immediately before it on line 596 prints `- g_{wz} g_z⁻¹ (g_t + g_w f)` consistently).
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2312_06180.auxDerivSignCounterexampleDAE` (`ẇ = 0`, `0 = e^z - e^{-t}`) shows that the true total derivative along solutions is `-e^{-t}`, whereas the printed formula evaluates to `+e^{-t}` (`deriv_jacGz_ne_printed_auxDerivSignCounterexampleDAE`), and using the printed formula in `auxiliaryBlockD` fails to satisfy the residual exponential decay equation of Lemma III.2 (`not_residual_ode_of_printed_dF_auxDerivSignCounterexampleDAE`).
- **Repair (`Preliminaries.lean`, `VariationalEquivalence.lean`, `AuxiliaryODEStability.lean`)**: All auxiliary ODE lemmas accept the exact total time derivatives `HasDerivAt E (dE t) t` and `HasDerivAt F (dF t) t` along base solutions, computed cleanly via `TimeVaryingDAE.hasDerivAt_algVel_of_isSolution` and `TimeVaryingDAE.totalDerivMatrix` / `TimeVaryingDAE.dJacGw` / `TimeVaryingDAE.dJacGz`.

---

### 3. Proposition III.3 (`ieeecolor.tex:737` and Footnote 2 at `728–734`)

- **Compiled proof (`arXiv:2312.06180v1`)**: Line 737 writes
  $$\|\Phi(t_0, s)\| \le \|\Phi(s, t_0)\|^{-1} \le \underline{c} e^{\overline{\alpha}(s - t_0)}$$
  from the lower bound `c̲ e^{-ᾱ(s - t₀)} ‖v‖ ≤ ‖Φ(s, t₀) v‖`, and Footnote 2 / line 725 bounds `‖(g_z⁻¹ g_w Φ(t, t₀))‖` from `‖[Φ(t, t₀)  0; g_z⁻¹ g_w Φ(t, t₀)  0]‖ ≤ c' e^{-α' t}`.
- **Note**:
  1. On line 737, inverting `c̲ e^{-ᾱ(s - t₀)} ‖v‖ ≤ ‖Φ(s, t₀) v‖` produces factor `c̲⁻¹` rather than `c̲` (and `‖Φ(t₀, s)‖ = ‖Φ(s, t₀)⁻¹‖` rather than the reciprocal of the operator norm `‖Φ(s, t₀)‖⁻¹`).
  2. On line 725, the variational DAE exponential decay constant bounds the trajectory norm relative to `‖(ξ₀, ν₀)‖_p`, which requires the initial algebraic sensitivity `(1 + K₀)` bound when passing from `‖ξ₀‖_p` to `‖(ξ₀, ν₀)‖_p` (and Footnote 2 applies to a single block column `[M  0; N  0]`).
- **Repair (`MatrixMeasure.lean`, `AuxiliaryODEStability.lean`)**: `norm_l1LinearPropagator_symm_le_of_lower_bound` proves the sharp bound `‖Φ(t₀, s)‖ ≤ c̲⁻¹ e^{ᾱ(s - t₀)}`, `norm_toLpCLM_bottomLeft_le_fromBlocks_zero_right` proves Footnote 2 cleanly, and `auxiliaryODE_exp_decay_of_variational_exp_stable` establishes Proposition III.3 with the explicit initial-sensitivity factor.

---

### 4. Theorem III.4 (`ieeecolor.tex:783, 856–888`) and Corollary IV.2 (`ieeecolor.tex:999–1010`)

- **Compiled statements (`arXiv:2312.06180v1`)**: Theorem III.4 assumes boundedness of `‖M⁻¹‖ ‖M‖` (evaluated at the same time `t`), and line 866 bounds `‖M(t)⁻¹ p(t)‖ ≤ e^{-β t} ‖M⁻¹‖ ‖M‖ ‖(ξ_γ(0), ν_γ(0))‖`. Similarly, Corollary IV.2 (lines 999–1010) omits an explicit uniform bound on `‖M(w,z)⁻¹‖ ‖M(w,z)‖` in its statement, and line 1008 writes `ν = [(∂g/∂z)]⁻¹ (∂g/∂w) ξ` without a minus sign.
- **Note**: Because Coppel's inequality gives `‖M(t) col(ξ_γ(t), ν_γ(t))‖_q ≤ e^{-β(t - t₀)} ‖M(t₀) col(ξ_γ(t₀), ν_γ(t₀))‖_q`, pulling back to `(ξ_γ(t), ν_γ(t))` yields the **two-time** condition ratio `‖M(t)⁻¹‖_q ‖M(t₀)‖_q` rather than the same-time condition number `‖M(t)⁻¹‖_q ‖M(t)‖_q`. For `M(t) = e^{-2t} I`, `‖M(t)⁻¹‖_q ‖M(t)‖_q = 1` identically, yet `‖M(t)⁻¹‖_q ‖M(t₀)‖_q = e^{2(t - t₀)}` grows unboundedly. In addition, line 1008 omits the minus sign in `ν = -F⁻¹ E ξ`.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2312_06180.thm1WeightCounterexampleDAE` (`ẇ = 0`, `0 = -z`) with `M(t) = e^{-2t} I₂` satisfies `‖M(t)⁻¹‖_q ‖M(t)‖_q = 1` and `μ_q(J_M(t)) = -2` identically (`thm1WeightCounterexample_weightedJacobian_lpLogNorm`), yet admits constant nonzero solutions `w(t) = w₀` and is not contracting (`not_isContracting_thm1WeightCounterexampleDAE`).
- **Repair (`AuxiliaryODEStability.lean`, `ReducedContraction.lean`)**: Theorem III.4 (`auxiliaryODE_exp_decay_of_lpLogNorm_le`, `TimeVaryingDAE.isContracting_of_weightedAuxiliaryJacobian_lpLogNorm_le`, `TimeVaryingDAE.isContracting_of_lpLogNorm_weightedAuxiliaryJacobianAt_le`) requires the uniform two-time condition bound `‖M(t)⁻¹‖_q ‖M(t₀)‖_q ≤ C_M`. Corollary IV.2 (`reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le`, `TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`, `TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`) imposes the uniform two-point condition bound `‖M(w₁, z₁)⁻¹‖_q ‖M(w₂, z₂)‖_q ≤ C_M` on `W × Z` (automatically satisfied for nonsingular constant `M`) and uses `ν = -F⁻¹ E ξ`.

---

### 5. Remark III.5 (Eq. (44), `ieeecolor.tex:896–906`)

- **Compiled formula (`arXiv:2312.06180v1`)**: Eq. (44) displays
  $$\begin{bmatrix} A^\top & C^\top F^{-\top} \\ B^\top & D^\top F^{-\top} \end{bmatrix} P(t) + P(t) \begin{bmatrix} A & B \\ F^{-1} C & F^{-1} D \end{bmatrix} + \dot{P}(t) \le -\beta P(t)$$
  as the reformulation of `μ₂(J_M(t)) ≤ -β` for `P(t) = M(t)ᵀ M(t)`.
- **Note**:
  1. The lower blocks of `A_aux` carry minus signs (`-F⁻¹ C` and `-F⁻¹ D`, matching Eqs. (39) and (40)), rather than `+F⁻¹ C` and `+F⁻¹ D`.
  2. Under the congruence transformation `P = Mᵀ M`, the symmetric matrix measure condition `μ₂(J_M) ≤ -β`, i.e. `J_Mᵀ + J_M ≤ -2β I`, translates to `A_auxᵀ P + P A_aux + Ṗ ≤ -2β P(t)` (with factor `2β`, not `β`).
- **Verification & Counterexample (`Counterexamples.lean`, `AuxiliaryODEStability.lean`)**: `riccati_congruence_weightedAuxiliaryJacobian` and `lpLogNorm_two_weightedAuxiliaryJacobian_le_iff_riccati` establish the exact congruence identity and equivalence with `-2β P(t)`, while `riccati_factor_counterexample` constructs a `1 ⊕ 1` system with `P = I₂` satisfying `A_auxᵀ P + P A_aux ≤ -P` (with `-F⁻¹ C, -F⁻¹ D`) for which `μ₂(J_M) = -3/4 > -1`.

---

### 6. Example IV.1 (`ieeecolor.tex:948–965`)

- **Compiled display (`arXiv:2312.06180v1`)**: At `γ = 0, M = I₃`, lines 948–965 display `(3,2)` entry `0` and `(3,3)` entry `-4 / (3 + 0.5 cos z)` in the auxiliary ODE matrix `J_M(t)`, concluding `μ₁(J_M(t)) < -0.5` everywhere and deducing global contraction from Theorem III.4.
- **Note**: For `g(t, w, z) = 4 z + 0.5 sin z + w₁ + (3 + sin t) w₂`, differentiating `E(t) = [1, 3 + sin t]` gives `dE/dt = [0, cos t]`, so `C(t) = dE/dt + E A = [0, cos t - (3 + cos t)] = [0, -3]` and the `(3, 2)` entry of `A_aux = J_M(t)` is `3 / (4 + 0.5 cos z) ≠ 0`. Moreover, `F(t) = [4 + 0.5 cos z]`, so `D(t) = dF/dt + E B = dF/dt + 0.5 sin z`, giving `(3, 3)` entry `-(dF/dt + 0.5 sin z) / (4 + 0.5 cos z)` instead of `-4 / (3 + 0.5 cos z)` (with `dF/dt = -0.5 sin(z) ż`, note that along solutions with `z(π/2) = π`, both `sin π = 0` and `(3, 3)` vanish). At the admissible initial state `(t₀, w₀, z₀) = (π/2, [-4π, 0]ᵀ, [π])`, the true weighted auxiliary Jacobian has column-2 sum (`0`-indexed `Sum.inl 1`) equal to `3/28`, so `μ₁(J_M(π/2)) = 3/28 > 0`, giving a counterexample to `μ₁(J_M(t)) < -0.5`.
- **Counterexamples & Repaired Proof (`NonlinearExample.lean`)**:
  - `lpLogNorm_one_exam1JM_lt_neg_half` verifies the `μ₁ < -0.5` inequality for the displayed matrix `exam1JM`.
  - `ex1DAE_auxiliaryBlockC_zero_eq`, `ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two`, `ex1DAE_exists_admissible_lpLogNorm_one_pos`, `ex1DAE_weightedJacobian_three_three_eq`, and `ex1DAE_weightedJacobian_three_three_at_pi_div_two_ne` prove the exact `(3, 2)` and `(3, 3)` entries and witness an admissible smooth trajectory with `μ₁(J_M(π/2)) = 3/28 > 0`.
  - `isContracting_ex1DAE` gives a direct, self-contained proof that `ex1DAE` is nevertheless globally `ℓ¹`-contracting for every `t₀ ∈ ℝ` with contraction rate `α = 1/35`, via bi-Lipschitz inversion of `z ↦ 4z + 0.5 sin z` and Coppel's inequality on the reduced secant system.

---

### 7. Example IV.3 (`ieeecolor.tex:1078`)

- **Compiled display (`arXiv:2312.06180v1`)**: Line 1078 writes
  $$\delta\dot{P} = \left(-3 + \frac{\sin\theta - \cos\theta}{2V}\right)\delta P - \frac{\sin\theta + \cos\theta}{2V}\delta\theta.$$
- **Note**: Substituting `δν = -F⁻¹ E (δP, δQ)ᵀ` into `δṖ = -3 δP - δθ` yields `δQ` (not `δθ`) as the second variable multiplying `-(sin θ + cos θ)/(2V)`. Line 1091 prints the correct `(1, 2)` entry of the reduced Jacobian matrix `J_M(V, θ)`.
- **Verification (`InverterPowerSystem.lean`)**: `inverterPowerNumericalDAE_reducedVariationalMatrix` verifies the exact `2 × 2` reduced variational matrix matching `inverterReducedJM` (`ieeecolor.tex:1091`); `isContractingOn_inverterPowerNumericalDAE_of_convex` / `exp_convergence_inverterPowerNumericalDAE_of_convex` prove local contraction and exponential convergence to `(P*, Q*, θ*, V*) = (1, -1, 0, 1)` for any convex operating region `W` with `0 < P - Q` and `√((P² + Q²)/2) ∈ [0.95, 1.05]` paired with `inverterOperatingZ = [-π/2, π/2] × [0.95, 1.05]`, instantiated concretely by `isContractingOn_inverterPowerNumericalDAE` / `exp_convergence_inverterPowerNumericalDAE` on `inverterOperatingW = [0.98, 1.02] × [-1.02, -0.98]`.

---

### 8. Example IV.5 (`ieeecolor.tex:1188–1200`)

- **Compiled display (`arXiv:2312.06180v1`)**: Using `M(t) = e⁻ᵗ I₃` and `γ = 1` for the Luenberger observer, lines 1188–1200 display `J_M(t) = e^{-2t} K(t) ≤ -I` (where `K(t)` is the symmetric matrix `ex3SymmetricMatrix t`) and invoke `‖M(t)⁻¹‖ ‖M(t)‖ = 1` (line 882–887) via Theorem III.4.
- **Note**:
  1. For `M(t) = e⁻ᵗ I₃`, `Ṁ(t) M(t)⁻¹ = -I₃` and `M(t) A_aux(t) M(t)⁻¹ = A_aux(t)`, so `J_M(t) = -I₃ + A_aux(t)` carries **no** factor `e⁻²ᵗ`, satisfies `J_M(t)ᵀ + J_M(t) = K(t)`, and has exact Euclidean matrix measure `μ₂(J_M(t)) = -1/2 > -1` (since `⟨x, K(t) x⟩ = -‖x‖₂²` along `x(t) = [cos t, -sin t, 0]ᵀ`).
  2. The displayed matrix `e^{-2t} K(t)` fails `e^{-2t} K(t) ≤ -I₃` for every `t > 0`, since along the unit vector `x(t) = [cos t, -sin t, 0]ᵀ`, `⟨x(t), e^{-2t} K(t) x(t)⟩ = -e^{-2t} > -1 = -‖x(t)‖₂²`.
  3. The weight `M(t) = e⁻ᵗ I₃` violates the two-time condition bound of Theorem III.4, since `‖M(t)⁻¹‖₂ ‖M(t₀)‖₂ = e^{t - t₀}` is unbounded on `[t₀, ∞)`.
- **Counterexamples & Repaired Proof (`ObserverDesign.lean`)**:
  - `ex3Observer_weightedJacobian_bounds`, `ex3DisplayedMatrix_not_le_neg_one`, and `ex3Observer_exp_weight_cond_unbounded` formalize all three discrepancies.
  - `ex3Observer_isContracting`, `ex3Observer_exp_tracking`, and `ex3Observer_tracks_khalilUnstableTrajectory` prove global `ℓ²`-contraction (at rate `α = 1/56`) and global exponential tracking of the observer via an explicit uniformly positive definite, `π`-periodic quadratic Lyapunov metric `P(t)` (`5 I₂ ≤ P(t) ≤ 28 I₂`, `Ṗ + A_err(t)ᵀ P + P A_err(t) ≤ -I₂`).

---

### 9. Corollary IV.4 (`TimeVaryingObserver.isObserver_of_lpLogNorm_le`)

- **Compiled statement (`arXiv:2312.06180v1`)**: Corollary IV.4 applies Theorem III.4 to the observer DAE system (treating the output `y = h(t, w)` as an algebraic constraint) to conclude that the observer achieves global exponential state tracking `‖ŵ(t) - w(t)‖ ≤ c e^{-α(t - t₀)} ‖ŵ(t₀) - w(t₀)‖`.
- **Note**: Because Corollary IV.4 invokes Theorem III.4 and Proposition III.1 on the observer DAE, it requires the two-time weight condition-number bound `hM_cond` and the uniform initial output-Jacobian bound `hH_bound` at `t₀`. In `ObserverDesign.lean`, the initial output Lipschitz bound `‖h(t₀, ŵ₀) - h(t₀, w(t₀))‖_q ≤ K₀ ‖ŵ₀ - w(t₀)‖_q` follows directly from `hH_bound` via the Mean Value Theorem, so no separate Lipschitz hypothesis is needed in `TimeVaryingObserver.isObserver_of_lpLogNorm_le` (whereas `TimeVaryingObserver.exp_tracking_state_of_isContracting`, which assumes only `IsContracting`, retains `hh_lip`). Conversely, `hH_bound` itself cannot be dropped even when `M = I` and the observer DAE is globally contracting.
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2312_06180.cor4CounterexampleObserver` (`ẇ₁ = -2 w₁`, `ẇ₂ = -2 w₂`, `y = w₂³`, innovation `l(t, ẑ, z) = (ẑ - z, 0)`) has constant `M = I₃`, `‖M(t)⁻¹‖₁ ‖M(t₀)‖₁ = 1`, `μ₁(J_M(t)) = -2` identically for `γ = 6` (`cor4CounterexampleObserver_weightedJacobian_lpLogNorm`), and a globally `ℓ¹`-contracting observer DAE (`isContracting_cor4CounterexampleObserver`), yet fails uniform exponential state tracking (`not_isObserver_cor4CounterexampleObserver`) because `∂h/∂w(0, w) = [0, 3 w₂²]` is unbounded.
- **Repair (`ObserverDesign.lean`)**: `TimeVaryingObserver.isContracting_toDAE_of_lpLogNorm_le` and `TimeVaryingObserver.isObserver_of_lpLogNorm_le` state the two sharp regularity bounds in addition to the $C^1$ global flow assumptions:
  1. `hM_cond`: the uniform two-time condition-number bound `‖M(t)⁻¹‖_q ‖M(t₀)‖_q ≤ C_M` inherited from Theorem III.4;
  2. `hH_bound`: the uniform bound `‖(∂h/∂w)(t₀, w₀)‖_q ≤ K₀` at `t₀` inherited from Proposition III.1's initial algebraic sensitivity bound, which also supplies the initial output Lipschitz bound `L_h = K₀`.

## Source & Attribution

- **Title**: *Contraction analysis of time-varying DAE systems via auxiliary ODE systems*
- **Author(s)**: Hao Yin, Bayu Jayawardhana, Stephan Trenn
- **Copyright**: Copyright © 2023 Hao Yin, Bayu Jayawardhana, Stephan Trenn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.06180 (`arXiv:2312.06180v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and worked system examples in `ieeecolor.tex` (up to `\end{document}` at line 1299) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.Analysis.ODE.LogarithmicNorm` and `TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`).

During formalization, mathematical discrepancies and explicit hypothesis clarifications in the compiled source (`arXiv:2312.06180v1`) were identified, witnessed by formal counterexamples where applicable, and repaired with sharp hypotheses and proofs (all logged in detail in [Formalization Notes](#formalization-notes)):

1. **Proposition III.1 & Eq. (6)**: `UGES ⇒ Contracting` omits a uniform initial algebraic sensitivity bound `K₀` at `t₀`; repaired with `prop1CounterexampleDAE` as counterexample and sharp equivalence `TimeVaryingDAE.isContracting_iff_isVariationalUGES`.
2. **Auxiliary ODE chain-rule display (Eq. (28), line 596)**: sign discrepancies in the printed formula for `d/dt(∂g/∂z)`; witnessed by `auxDerivSignCounterexampleDAE` and formalized using exact total derivatives.
3. **Proposition III.3 (line 737 & Footnote 2)**: `c̲` appears in place of `c̲⁻¹`, and the block bound requires initial algebraic sensitivity normalization; repaired in `auxiliaryODE_exp_decay_of_variational_exp_stable`.
4. **Theorem III.4 & Corollary IV.2**: same-time `‖M(t)⁻¹‖_q ‖M(t)‖_q ≤ C_M` is insufficient without two-time control `‖M(t)⁻¹‖_q ‖M(t₀)‖_q ≤ C_M` (witnessed by `thm1WeightCounterexampleDAE`), and line 1008 omits the minus sign in `ν = -F⁻¹ E ξ`.
5. **Remark III.5 (Eq. (44), lines 896–906)**: lower blocks of `A_aux` carry minus signs (`-F⁻¹ C`, `-F⁻¹ D`) and `μ₂(J_M) ≤ -β` corresponds to `-2β P(t)` (witnessed by `riccati_factor_counterexample`).
6. **Example IV.1 (lines 948–965)**: at `γ = 0, M = I₃`, the `(3,2)` and `(3,3)` entries of `J_M(t)` were misprinted, giving `μ₁(J_M(π/2)) = 3/28 > 0` at an admissible state; global `ℓ¹` contraction (`α = 1/35`) is proved directly via the reduced secant system (`isContracting_ex1DAE`).
7. **Example IV.3 (line 1078)**: inline `δṖ` writes `δθ` for `δQ` (matrix `J_M` on line 1091 is accurate).
8. **Example IV.5 (lines 1188–1200)**: with `M(t) = e⁻ᵗ I₃`, `J_M` lacks an `e⁻²ᵗ` factor, `e⁻²ᵗ K(t) ≤ -I₃` fails for all `t > 0`, and `‖M(t)⁻¹‖₂ ‖M(t₀)‖₂ = e^(t - t₀)` is unbounded; global exponential tracking is proved via a bounded `π`-periodic quadratic Lyapunov metric (`ex3Observer_isContracting`, `ex3Observer_exp_tracking`).
9. **Corollary IV.4**: `TimeVaryingObserver.isObserver_of_lpLogNorm_le` adds the explicit hypotheses `hM_cond` (two-time condition-number bound) and `hH_bound` (initial output-Jacobian bound, which implies initial output Lipschitz continuity via the Mean Value Theorem and is witnessed necessary by `cor4CounterexampleObserver`) to establish global exponential state tracking.

Post-`\end{document}` draft fragments (lines 1300–1921) and numerical simulation trajectory plots (`Fig. 1`–`Fig. 3`) are outside formalization scope (the underlying analytical trajectories, contraction bounds, and observer convergence guarantees are formalized directly).

## Module Architecture

| Module | Contents | Source coverage (`ieeecolor.tex`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2312_06180/MatrixMeasure.lean](Papers/arxiv_2312_06180/MatrixMeasure.lean) | Matrix measures `μ₁`, `μ₂`, `μ_∞` and block `ℓᵖ` norm inequalities | Eqs. (8)–(9), Footnotes 1–2 |
| [Papers/arxiv_2312_06180/Defs.lean](Papers/arxiv_2312_06180/Defs.lean) | `TimeVaryingDAE`, `TimeInvariantDAE`, `TimeVaryingPlant`, `TimeVaryingObserver` | Eq. (1), Defs. II.1–II.2, time-invariant DAE, time-varying plant & observer |
| [Papers/arxiv_2312_06180/Preliminaries.lean](Papers/arxiv_2312_06180/Preliminaries.lean) | Variational elimination, `timeVaryingCounterexampleDAE`, auxiliary ODE, Lemma III.2, `exam3DAE`, Coppel decay | Eq. (7), Eq. (28), Lemma III.2, Eq. (31), Eq. (40) |
| [Papers/arxiv_2312_06180/VariationalEquivalence.lean](Papers/arxiv_2312_06180/VariationalEquivalence.lean) | Matrix-inverse regularity, implicit algebraic velocity, Proposition III.1, reduced-system decay | Proposition III.1, Eq. (6), Lemma III.2 |
| [Papers/arxiv_2312_06180/Counterexamples.lean](Papers/arxiv_2312_06180/Counterexamples.lean) | Real-carrier counterexamples and algebraic identities for source discrepancies | Proposition III.1, line 596, Theorem III.4, Remark III.5, Corollary IV.4 |
| [Papers/arxiv_2312_06180/ReducedContraction.lean](Papers/arxiv_2312_06180/ReducedContraction.lean) | Time-invariant DAE equilibria, local contraction, and exponential stability | Corollary IV.2 (reduced Jacobian criterion) |
| [Papers/arxiv_2312_06180/AuxiliaryODEStability.lean](Papers/arxiv_2312_06180/AuxiliaryODEStability.lean) | Parameter threshold for `γ`, state-space total derivatives, weighted Jacobian contraction, Riccati criterion | Proposition III.3, Theorem III.4, Remark III.5 (Eq. (44)) |
| [Papers/arxiv_2312_06180/InverterPowerSystem.lean](Papers/arxiv_2312_06180/InverterPowerSystem.lean) | Droop-controlled inverter power source stabilization and polar constraint inverse | Example IV.3 (droop-controlled inverter power system) |
| [Papers/arxiv_2312_06180/NonlinearExample.lean](Papers/arxiv_2312_06180/NonlinearExample.lean) | Nonlinear time-varying DAE discrepancy analysis and repaired global `ℓ¹` contraction | Example IV.1 (nonlinear time-varying DAE) |
| [Papers/arxiv_2312_06180/ObserverDesign.lean](Papers/arxiv_2312_06180/ObserverDesign.lean) | Nonlinear observer contraction/tracking criterion and Luenberger observer for Khalil's plant | Corollary IV.4, Example IV.5 (Luenberger observer) |
| [Formalization Notes](#formalization-notes) | Detailed log of the 9 source discrepancies, hypothesis clarifications, and repairs | `arXiv:2312.06180v1` (`lines 1–1299`) |

## Main Results Index

| Source Item (`ieeecolor.tex`) | Key Lean Declarations (`Papers.arxiv_2312_06180.*`) |
|:--- |:--- |
| Matrix measure (Eqs. (8)–(9)) | `tendsto_lpLogNorm_nhdsGT`, `lpLogNorm_one_eq_sup'`, `lpLogNorm_one_eq_lpLogNorm_top_transpose`, `lpLogNorm_two_le_iff_inner_le` |
| Time-varying DAE & contraction (Def. II.1) | `TimeVaryingDAE`, `TimeVaryingDAE.IsAdmissibleInit`, `TimeVaryingDAE.IsSolution`, `TimeVaryingDAE.IsIndexOne`, `TimeVaryingDAE.IsContracting` |
| Variational DAE & UGES (Def. II.2) | `IsVariationalDAESolution`, `TimeVaryingDAE.IsVariationalSolutionAlong`, `TimeVaryingDAE.IsVariationalUGES`, `reducedVariationalMatrix` |
| Unbounded `(∂g/∂z)⁻¹(∂g/∂w)` example (Eq. (7)) | `timeVaryingCounterexampleDAE`, `isSolution_timeVaryingCounterexampleDAE`, `not_isContracting_timeVaryingCounterexampleDAE` |
| Proposition III.1 & Eq. (6) | `TimeVaryingDAE.isVariationalUGES_of_isContracting`, `TimeVaryingDAE.isContracting_of_isVariationalUGES`, `TimeVaryingDAE.isContracting_iff_isVariationalUGES`, `TimeVaryingDAE.reducedVariational_exp_decay_of_isVariationalUGES`, `not_isContracting_prop1CounterexampleDAE` |
| Auxiliary ODE & Lemma III.2 (Eq. (28)) | `auxiliaryODEMatrix`, `IsAuxiliaryODESolution`, `isAuxiliaryODESolution_of_isVariationalDAESolution`, `variationalDAE_exp_stable_of_auxiliaryODE_exp_stable`, `TimeVaryingDAE.isVariationalUGES_of_auxiliaryODE_uges` |
| Illustrative threshold example (Eq. (31)) | `exam3DAE`, `exam3_auxODE_gamma_one_not_tendsto_zero`, `exam3_auxODE_gamma_four_exp_decay`, `exam3DAE_auxiliaryODE_gamma_four_from_prop2` |
| Proposition III.3 | `auxiliaryODE_exp_decay_of_variational_exp_stable`, `TimeVaryingDAE.not_isVariationalUGES_and_not_isContracting_of_auxiliaryODE_unstable` |
| Theorem III.4 (Eq. (40)) | `weightedAuxiliaryJacobian`, `auxiliaryODE_exp_decay_of_lpLogNorm_le`, `TimeVaryingDAE.weightedAuxiliaryJacobianAt`, `TimeVaryingDAE.isContracting_of_weightedAuxiliaryJacobian_lpLogNorm_le`, `TimeVaryingDAE.isContracting_of_lpLogNorm_weightedAuxiliaryJacobianAt_le`, `not_isContracting_thm1WeightCounterexampleDAE` |
| Remark III.5 (Eq. (44)) | `lpLogNorm_two_weightedAuxiliaryJacobian_le_iff_riccati`, `riccati_congruence_weightedAuxiliaryJacobian`, `riccati_factor_counterexample` |
| Example IV.1 | `ex1DAE`, `contDiff_ex1DAE`, `isIndexOne_ex1DAE`, `ex1DAE_weightedJacobian_lpLogNorm_one_at_pi_div_two`, `isContracting_ex1DAE` |
| Corollary IV.2 | `TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`, `TimeInvariantDAE.exp_convergence_of_const_weightedReducedJacobian_lpLogNorm_le`, `TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`, `TimeInvariantDAE.exp_convergence_of_weightedReducedJacobian_lpLogNorm_le` |
| Example IV.3 | `inverterPowerDAE`, `inverterPowerNumericalDAE`, `isEquilibrium_inverterPowerNumericalDAE`, `lpLogNorm_one_inverterReducedJM_lt`, `isContractingOn_inverterPowerNumericalDAE_of_convex`, `exp_convergence_inverterPowerNumericalDAE_of_convex`, `isContractingOn_inverterPowerNumericalDAE`, `exp_convergence_inverterPowerNumericalDAE` |
| Corollary IV.4 | `TimeVaryingObserver.toDAE`, `TimeVaryingObserver.isContracting_toDAE_of_lpLogNorm_le`, `TimeVaryingObserver.isObserver_of_lpLogNorm_le`, `cor4CounterexampleObserver`, `not_isObserver_cor4CounterexampleObserver` |
| Example IV.5 | `ex3Plant`, `ex3Observer`, `hasDerivAt_khalilPlant_unstable_trajectory`, `ex3DisplayedMatrix_not_le_neg_one`, `ex3Observer_exp_weight_cond_unbounded`, `ex3Observer_isContracting`, `ex3Observer_exp_tracking`, `ex3Observer_tracks_khalilUnstableTrajectory` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2312_06180.MatrixMeasure Papers.arxiv_2312_06180.Defs Papers.arxiv_2312_06180.Preliminaries Papers.arxiv_2312_06180.VariationalEquivalence Papers.arxiv_2312_06180.Counterexamples Papers.arxiv_2312_06180.AuxiliaryODEStability Papers.arxiv_2312_06180.ReducedContraction Papers.arxiv_2312_06180.InverterPowerSystem Papers.arxiv_2312_06180.NonlinearExample Papers.arxiv_2312_06180.ObserverDesign
lake exe axioms --module Papers.arxiv_2312_06180.ObserverDesign
```
