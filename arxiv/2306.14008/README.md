# Fairness Enhancement of UAV Systems with Hybrid Active-Passive RIS (`arXiv:2306.14008v1`)

Lean 4 formalization of the hybrid active-passive reconfigurable intelligent surface (RIS) aided UAV communication models, convex successive convex approximation (SCA) subproblems, closed-form beamforming and phase solutions, and block coordinate ascent (BCA--SCA) convergence analysis from **arXiv:2306.14008v1**.

## Formalization Notes

The notes below record mathematical and typographical discrepancies observed in the compiled source `main.tex` (`arXiv:2306.14008v1`), together with machine-checked Lean 4 counterexamples (on well-posed networks satisfying all standing assumptions of the paper) and the amended formulations formalized in `Papers.arxiv_2306_14008`.

---

### 1. Complex Transpose in Lemma 1, Eq. (12) (`main.tex:216`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:216`, invoked at lines `474` and `832`)**:
  For $\mathbf{x}, \mathbf{c}, \mathbf{x}_0 \in \mathbb{C}^n$, equation (12) defines
  $$F_{\mathtt{qua}}(\mathbf{x}; \mathbf{c}, \mathbf{x}_0) \triangleq 2(\mathbf{c} - \mathbf{x}_0)^{\mathsf{T}}(\mathbf{x} - \mathbf{x}_0) - \|\mathbf{x}_0 - \mathbf{c}\|^2,$$
  using the bilinear transpose rather than the real part of the Hermitian inner product. Over $\mathbb{C}^n$ (which is explicitly required at `main.tex:474` and `main.tex:832` when approximating $\|\bar{\mathbf{Q}}_k^{1/2}\boldsymbol{\alpha}\|^2$ and $\|\bar{\mathbf{D}}_k^{1/2}[t]\boldsymbol{\psi}[t]\|^2$), the transpose formula can be non-real and can strictly underestimate $f_{\mathtt{qua}}(\mathbf{x}; \mathbf{c}) = -\|\mathbf{x} - \mathbf{c}\|^2$ even when its value happens to be real.
- **Lean counterexample**: `Papers.arxiv_2306_14008.fQuaLiteral_counterexample` (`ApproximationLemma.lean`) exhibits $n = 1$, $\mathbf{c} = 0$, $\mathbf{x}_0 = j$, $\mathbf{x} = 0$, and $\mathbf{x}_1 = 1$ with $\mathrm{Im}(F_{\mathtt{qua}}^{\mathrm{lit}}(\mathbf{x}_1)) = -2 \neq 0$ and $\mathrm{Re}(F_{\mathtt{qua}}^{\mathrm{lit}}(\mathbf{x})) = -3 < 0 = f_{\mathtt{qua}}(\mathbf{x}; \mathbf{c})$. When all vectors have zero imaginary parts, `FQuaLiteral_real_eq` shows exact agreement with the real part.
- **Formalized statement**: `FQua` and `lemma_approx_norm_square` (`ApproximationLemma.lean`, backed by `Optimization.negNormSqMajorant` and `Optimization.neg_norm_sub_sq_le`), defining $F_{\mathtt{qua}}(\mathbf{x}; \mathbf{c}, \mathbf{x}_0) = 2\,\mathrm{Re}\{(\mathbf{c} - \mathbf{x}_0)^{\mathsf{H}}(\mathbf{x} - \mathbf{x}_0)\} - \|\mathbf{x}_0 - \mathbf{c}\|^2$.

---

### 2. Omitted Positive Semidefiniteness Hypothesis in Lemma 1, Eq. (15) (`main.tex:211, 222`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:211, 222`)**:
  Lemma 1 defines $f_{\mathtt{qol}}(\mathbf{x}, y; \mathbf{C}) \triangleq -(\mathbf{x}^{\mathsf{H}}\mathbf{C}\mathbf{x})/y$ for general $\mathbf{C} \in \mathbb{C}^{n \times n}$ without stating $\mathbf{C} \succeq \mathbf{0}$ (every instantiation in Sections III--IV uses a Hermitian positive semidefinite matrix). When $\mathbf{C}$ is not positive semidefinite, $f_{\mathtt{qol}}$ is not concave and the tangent bound $F_{\mathtt{qol}}$ can strictly underestimate $f_{\mathtt{qol}}$.
- **Lean counterexample**: `Papers.arxiv_2306_14008.qol_not_psd_counterexample` (`ApproximationLemma.lean`) takes $n = 1$, $\mathbf{C} = [-1]$ (Hermitian, not positive semidefinite), $\mathbf{x} = [2]$, $\mathbf{x}_0 = [1]$, $y = y_0 = 1$, yielding $F_{\mathtt{qol}}(\mathbf{x}, y; \mathbf{C}, \mathbf{x}_0, y_0) = -3 < 4 = f_{\mathtt{qol}}(\mathbf{x}, y; \mathbf{C})$.
- **Formalized statement**: `lemma_approx_qol` and `convexOn_FQol` (`ApproximationLemma.lean`) include `C.PosSemidef`.
- *(Source label note: `main.tex:218` and `220` also swap the internal TeX labels `approx_bil_neg` for Eq. (13) and `approx_bil_pos` for Eq. (14) relative to $\delta_s = +1$ and $\delta_s = -1$.)*

---

### 3. Bilinear Majorant Signs for $c_{2,\cdot} \le 0$ in the Section III-B Location SCA Constraints (`main.tex:397–405`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:397–399, 404–405`)**:
  In the $\hat{a}_k$ and $\bar{a}_{kj}$ slack constraints (`main.tex:347–360`), when $c_{2,\cdot} \le 0$, the bilinear terms are $-|c_{2,kk}|\bar{v}_{0,k}\bar{v}_1$ (upper bounded via $+|c_{2,kk}|\bar{v}_{0,k}\bar{v}_1 = |c_{2,kk}| f_{\mathtt{bil}}(\bar{v}_{0,k}, \bar{v}_1; +1)$ on the LHS of the convexified $\hat{a}_k$ constraint) and $-|c_{2,kj}|\hat{v}_{0,k}\hat{v}_1 = +|c_{2,kj}| f_{\mathtt{bil}}(\hat{v}_{0,k}, \hat{v}_1; -1)$ (on the RHS of the convexified $\bar{a}_{kj}$ constraint). However, lines `398` and `404` write $-|c_{2,kk}|\bar{F}_{\mathtt{bil},kk}^{(i)}$ and $-|c_{2,kj}|\hat{F}_{\mathtt{bil},kj}^{(i)}$ where $\mathrm{sgn}(c_{2,\cdot}) = -1$, subtracting $F_{\mathtt{bil}}(\cdot; -1)$ (which already contains the negative sign of $-xy$) instead of adding $+|c_2|F_{\mathtt{bil}}(\cdot; +1)$ and $+|c_2|F_{\mathtt{bil}}(\cdot; -1)$, respectively.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_14008.locNumMajorantLiteral_counterexample` (`StaticLocationConvexity.lean`) exhibits a well-posed, feasible 2-UE static-UAV network with $c_{2,00} = -2 < 0$ and feasible distance slacks where the literal surrogate from line `398` (`locNumMajorantLiteral`) strictly over-relaxes the exact slack bound (`locNumSlackBound < -locNumMajorantLiteral`).
  - `Papers.arxiv_2306_14008.locDenMajorantLiteral_counterexample` (`StaticLocationConvexity.lean`) exhibits $c_{2,01} = -2 < 0$ where the literal denominator surrogate from line `404` (`locDenMajorantLiteral`) strictly exceeds `locDenSlackBound` even at the anchor point $s_0$.
- **Formalized statement**: `locNumMajorant` and `locDenMajorant` in `StaticLocationConvexity.lean` use `+|c₂| * FBilPos` in the `c₂ ≤ 0` branch of the $\hat{a}_k$ surrogate and `+|c₂| * FBilNeg` in the `c₂ ≤ 0` branch of the $\bar{a}_{kj}$ surrogate, restoring both convexity and soundness (`staticLocApprox_sound`, `convex_staticLocApproxFeasible`).

---

### 4. Omitted Leading Minus Signs in the Section IV-C Trajectory Channel-Gain Surrogate (`main.tex:712–715`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:712–715`)**:
  In the convex trajectory channel-gain constraint (`main.tex:712–715`), the right-hand side reads
  $$\bar{c}_{0,k}[t] F_{\mathtt{qua}}(\hat{v}_{0,k}[t]; 0, \hat{v}_{0,k}[t]^{(i)}) + \bar{c}_{1,k}[t] F_{\mathtt{qua}}(\hat{v}_1[t]; 0, \hat{v}_1[t]^{(i)}) + |\bar{c}_{2,k}[t]| F_{\mathtt{bil}}(\bar{v}_{0,k}[t], \bar{v}_1[t]; \dots),$$
  omitting the leading minus signs on the quadratic terms and on the bilinear term (since $F_{\mathtt{qua}}(\cdot; 0, x_0)$ majorizes $-x^2$ and $F_{\mathtt{bil}}$ majorizes $\delta_s xy$, whereas $\hat{a}_k[t]$ must upper-bound $\bar{c}_{0,k}[t]\hat{v}_{0,k}^2 + \bar{c}_{1,k}[t]\hat{v}_1^2 + \bar{c}_{2,k}[t] v_0 v_1$).
- **Lean counterexample**: `Papers.arxiv_2306_14008.mobileTrajChannelMajorantLiteral_counterexample` (`MobileTrajectoryConvexity.lean`) constructs a well-posed feasible mobile-UAV network in which the literal right-hand side `mobileTrajChannelMajorantLiteral` is strictly negative at the anchor iterate while the exact slack gain is strictly positive, rendering the constraint $\hat{a}_k[t] \ge 0$ infeasible even at the anchor.
- **Formalized statement**: `mobileTrajChannelMajorant` (`MobileTrajectoryConvexity.lean`) includes the negative signs (`-c₀ * FQua ... - c₁ * FQua ... - |c₂| * ...`), ensuring concavity, anchor tightness (`mobileTrajApprox_tight`), and soundness (`mobileTrajApprox_sound`).

---

### 5. Extraneous UE Summation in Active RIS Power Surrogates (`main.tex:411, 724`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:411` and `main.tex:724`)**:
  1. In Section III-B, $c_{3,n} \triangleq \zeta_0 \|\mathbf{g}_{1,n}\|^2 \sum_{k=1}^K \|\mathbf{w}_k\|^2$ already sums over all UEs $k = 1, \dots, K$, so the inner $\sum_{k=1}^K$ printed inside the approximated active RIS power constraint at `main.tex:411` multiplies the reflected signal power by $K$.
  2. In Section IV-C, the TDMA system uses a single beamforming vector $\mathbf{w}[t]$ per time slot $t$, so $c_{3,n}[t] \triangleq \zeta_0 \|\mathbf{g}_{1,n}[t]\|^2 \|\mathbf{w}[t]\|^2$ should not include the summation $\sum_{k=1}^K \|\mathbf{w}[t]\|^2$ printed at `main.tex:724`.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_14008.staticRisPowerApproxLiteral_counterexample` (`StaticLocationConvexity.lean`) exhibits a well-posed $K = 2$ feasible static network achieving `staticRisPower = pMaxRis = 2` for which `staticRisPowerApproxLiteral = 4 > 2`.
  - `Papers.arxiv_2306_14008.mobileTrajC3Literal_counterexample` (`MobileTrajectorySlacks.lean`) exhibits a well-posed $K = 2$ feasible mobile network achieving `mobileSlotRisPower = pMaxRis = 2` for which using `mobileTrajC3Literal` yields `4 > 2`.
- **Amended formulations**: `IsStaticLocApproxFeasible` (`StaticLocationConvexity.lean`) omits the extraneous $\sum_{k=1}^K$ around `locPowerCoeff`, and `mobileTrajC3` (`MobileTrajectorySlacks.lean`) omits $\sum_{k=1}^K$.

---

### 6. Omitted $|\alpha_n[t]|^2$ Factor in Closed-Form Slot Power Allocation (`main.tex:594`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:594`)**:
  The closed-form slot power formula (`main.tex:594`) sets
  $$p^{\star}[t] = \min\left\{ p_{\mathrm{uav}}^{\max},\; \frac{p_{\mathrm{ris}}^{\max} - \sum_{n \in \mathcal{A}} |\alpha_n[t]|^2 \sigma_{\mathrm{r}}^2}{\sum_{n \in \mathcal{A}} \|\mathbf{h}_{1,n}[t]\|^2} \right\},$$
  omitting $|\alpha_n[t]|^2$ inside $\sum_{n \in \mathcal{A}}$ in the denominator, even though the active RIS power constraint (10j) (restated at `main.tex:590`) contains $\sum_{n \in \mathcal{A}} |\alpha_n[t]|^2 (\sigma_{\mathrm{r}}^2 + \|\mathbf{h}_{1,n}[t]\|^2 p^{\star}[t]) \le p_{\mathrm{ris}}^{\max}$.
- **Lean counterexample**: `Papers.arxiv_2306_14008.literalSlotPower_infeasible_counterexample` (`MobileBeamformingSubproblem.lean`) constructs a well-posed network with $|\alpha_0[0]| = 2$, $p_{\mathrm{uav}}^{\max} = 10$, $p_{\mathrm{ris}}^{\max} = 8$, where `literalSlotPower = 4` induces active RIS power $20 > 8$, whereas `optimalSlotPower = 1` satisfies the budget with equality.
- **Formalized statement**: `optimalSlotPower` (`MobileBeamformingSubproblem.lean`) includes `‖α_t n‖ ^ 2` in the denominator sum and satisfies `optimalSlotPower_risPower_le` and `optimalSlotPower_isGreatest`.

---

### 7. Omitted $\sigma_{\mathrm{r}}^2$ Factor in Active RIS Noise Matrix $\tilde{\mathbf{D}}_k$ (`main.tex:813`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:813`)**:
  Line `813` defines $\tilde{\mathbf{D}}_k \triangleq \tilde{\mathbf{H}}_{2,k}\tilde{\mathbf{H}}_{2,k}^{\mathsf{H}}$ without the factor $\sigma_{\mathrm{r}}^2$, despite writing $\sigma_{\mathrm{r}}^2 \|\boldsymbol{\psi}[t]^{\mathsf{T}} \tilde{\mathbf{H}}_{2,k}\|^2 + \sigma_{\mathrm{u}}^2 = \boldsymbol{\psi}[t]^{\mathsf{H}}\tilde{\mathbf{D}}_k\boldsymbol{\psi}[t] + \sigma_{\mathrm{u}}^2$ on the preceding line.
- **Lean counterexample**: `Papers.arxiv_2306_14008.tildeD_missing_sigmaR2_counterexample` (`MobileActiveRisSubproblem.lean`) exhibits a well-posed feasible network with $\sigma_{\mathrm{r}}^2 = 2 \neq 1$ where the literal matrix `literalActiveNoiseMatrix` disagrees with `mobileNoiseVar`, whereas `mobileActiveNoiseMatrix` matches it identically.
- **Formalized statement**: `mobileActiveNoiseMatrix` (`MobileActiveRisSubproblem.lean`) includes the factor `net.sigmaR2`, satisfying `mobileNoiseVar_eq_activeQuad`.

---

### 8. Algorithm 1 Step 5 Slack Update Variable (`main.tex:516`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:516`)**:
  Step 5 of Algorithm 1 states: *"Solve the RIS beamforming subproblem (Section III-C) with given $\{\mathbf{w}_k^{(i+1)}\}$, $\mathbf{v}^{(i+1)}$, and $\{\vartheta_k^{(i)}\}$ to obtain solutions $\boldsymbol{\alpha}^\star$ and $\{\vartheta_k^\star\}$. Set $\boldsymbol{\alpha}^{(i+1)} = \boldsymbol{\alpha}^\star$ and $\gamma_k^{(i+1)} = \gamma_k^\star, \forall k$."* Assigning $\gamma_k^{(i+1)} = \gamma_k^\star$ repeats the SINR slack update from Step 3 instead of updating the RIS denominator slack $\vartheta_k^{(i+1)} = \vartheta_k^\star$ solved in Step 5.
- **Lean counterexample**: `Papers.arxiv_2306_14008.staticAlg_step5_typo_counterexample` (`StaticAlgorithm.lean`) constructs a well-posed feasible hybrid-RIS network with $\sigma_{\mathrm{r}}^2 = 1 > 0$ where substituting $\gamma^{\star}$ for $\vartheta^{\star}$ violates `IsStaticRisStep` both at the current Step 5 update and as the anchor slack at the next iterate, whereas `canonicalStaticRisSlacks net v₀ w₀ α₁` satisfies both.
- **Formalized statement**: `IsStaticRisStep` and `IsStaticAlgSweep` (`StaticAlgorithm.lean`) update `risDenSlack` to $\vartheta^{(i+1)}$.

---

### 9. Unweighted Per-Slot Rate Constraint in the Section IV-D Active RIS Subproblem (`main.tex:816–827`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:816–827`)**:
  In Section IV-D, lines `819`--`826` define $\bar{r}_k[t] \triangleq \log(\boldsymbol{\psi}[t]^{\mathsf{H}}\bar{\mathbf{D}}_k[t]\boldsymbol{\psi}[t] + 2\,\mathrm{Re}\{\boldsymbol{\psi}[t]^{\mathsf{H}}\mathbf{d}_k[t]\} + \bar{z}_k[t])$ (an unweighted single-slot logarithm) alongside $\tilde{r}_k[t] \triangleq \frac{1}{T}\sum_{t=1}^T b_k[t]\log(\boldsymbol{\psi}[t]^{\mathsf{H}}\tilde{\mathbf{D}}_k\boldsymbol{\psi}[t] + \sigma_{\mathrm{u}}^2)$ (already time-averaged, indexed by $[t]$), and impose per-slot constraints $\bar{r}_{\mathrm{lb},k}^{(i)}[t] \ge \tau + \tilde{r}_{\mathrm{ub},k}^{(i)}[t]$ for all $k, t$ (`main.tex:826`). Whenever a UE $k$ is unscheduled in slot $t$ ($b_k[t] = 0$) with zero received signal, $\bar{r}_{\mathrm{lb},k}^{(i)}[t] = \tilde{r}_{\mathrm{ub},k}^{(i)}[t] = \log \sigma_{\mathrm{u}}^2$, forcing $0 \ge \tau$ and making the active RIS subproblem (`main.tex:828`) infeasible for every $\tau > 0$.
- **Lean counterexample**: `Papers.arxiv_2306_14008.mobileActiveRis_perSlotRate_counterexample` (`MobileActiveRisSubproblem.lean`) constructs a well-posed feasible $K = 2, T = 2$ TDMA network with $\tau = \frac{1}{2}\log 2 > 0$ satisfying the TDMA-averaged constraint `IsMobileActiveRisApproxFeasible`, while the literal per-slot inequality from lines `822` and `826` fails at the unscheduled slot $(t = 1, k = 0)$.
- **Formalized statement**: `IsMobileActiveRisApproxFeasible` (`MobileActiveRisSubproblem.lean`) enforces the TDMA-weighted time average $\frac{1}{T}\sum_{t=1}^T b_k[t]\bigl(\bar{r}_{\mathrm{lb},k}^{(i)}[t] - \tilde{r}_{\mathrm{ub},k}^{(i)}[t]\bigr) \ge \tau$ for all $k$, restoring soundness (`mobileActiveRisApprox_sound`), anchor tightness (`mobileActiveRisApprox_tight`), and convexity (`convex_mobileActiveRisApproxFeasible`).

---

### 10. Contradictory Binary Constraint in the Continuous Scheduling LP (`main.tex:558–563`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:558–563`)**:
  Line `558` relaxes the binary TDMA scheduling variables $b_k[t] \in \{0, 1\}$ to continuous $b_k[t] \in [0, 1]$, yet the scheduling LP in Section IV-A (`main.tex:562`) still lists the binary constraint (10d) ($b_k[t] \in \{0, 1\}$) inside the subject-to list alongside $0 \le b_k[t] \le 1$.
- **Lean witness**: `Papers.arxiv_2306_14008.mobileSched_binary_contradiction_witness` (`MobileBeamformingSubproblem.lean`) exhibits a well-posed network with fractional schedule $b_0[0] = 1/2$ satisfying the continuous LP constraints of `IsMobileSchedApproxFeasible` while violating $b_k[t] \in \{0, 1\}$.
- **Formalized statement**: `IsMobileSchedApproxFeasible` (`MobileBeamformingSubproblem.lean`) omits constraint (10d) to formalize the continuous LP relaxation (`convex_mobileSchedApproxFeasible`). Correspondingly, in Algorithm 2 (`MobileAlgorithm.lean`), the closed-form single-user beamforming and passive-phase operators (`mobileOptBeamformer_isBfStep`, `mobileOptPassiveRis_isStep`) require the single-UE-per-slot support condition `hSlot : ∀ t k, k ≠ schedUe t → b t k = 0` (automatically satisfied by every binary schedule via `exists_slotUe_of_binary`).

---

### 11. Mixed-Sign $\bar{c}_{2,k}[t]$ Trajectory-Freeze Degeneracy in the Section IV-C $\bar{v}_1[t]$ Slack Constraints (`main.tex:668–671, 707–711`)

- **Source statement (`arXiv:2306.14008v1`, `main.tex:654, 668–671, 707–711`)**:
  Line `654` notes that the sign of $\bar{c}_{2,k}[t]$ depends on both $k$ and $t$, yet the exact and convexified $\bar{v}_1[t]$ constraints (`main.tex:668–671` and `707–711`) introduce a single $k$-independent scalar slack $\bar{v}_1[t]$ subject to both sign branches across all $k \in \{1, \dots, K\}$. Whenever a slot $t$ has mixed signs across UEs ($\bar{c}_{2,k_0}[t] \ge 0$ and $\bar{c}_{2,k_1}[t] < 0$), both branches hold simultaneously and force $\bar{v}_1[t] = \hat{v}_1[t]$ and $\mathbf{v}[t] = \mathbf{v}[t]^{(i)}$.
- **Formalization treatment**: `IsMobileTrajSlackFeasible` (`MobileTrajectorySlacks.lean`) and `IsMobileTrajApproxFeasible` (`MobileTrajectoryConvexity.lean`) transcribe the printed scalar $\bar{v}_1[t]$ constraints faithfully; soundness (`mobileTrajApprox_sound`), anchor tightness (`mobileTrajApprox_tight`), and convexity (`convex_mobileTrajApproxFeasible`) hold unconditionally, with slot $t$ remaining anchored at $\mathbf{v}[t]^{(i)}$ whenever $\bar{c}_{2,k}[t]$ has mixed signs across UEs (indexing $\bar{v}_{1,k}[t]$ per UE avoids this freeze).

## Source & Attribution

- **Title**: *Fairness Enhancement of UAV Systems with Hybrid Active-Passive RIS*
- **Author(s)**: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti
- **Copyright**: Copyright © 2023 Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14008 (`arXiv:2306.14008v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Content (`arXiv:2306.14008v1`)**: Formalizes the mathematical definitions, optimization formulations, convex majorization lemmas, subproblem reformulations, closed-form updates, algorithm steps, and convergence theorems of `arXiv:2306.14008v1` across Sections II--IV (Section I provides introductory motivation, Section V presents numerical YALMIP/MOSEK Monte Carlo simulation plots and parameters, and Section VI summarizes prose conclusions):
  - **Section II (`SystemModel`, `ProblemFormulation`, `ApproximationLemma`)**: Hybrid active-passive RIS diagonal/Hadamard matrix decomposition, air-ground channel and Frobenius-norm active RIS power/noise models, static-UAV max-min problem $(\mathcal{P}_{\mathrm{loc}})$ and mobile-UAV TDMA max-min problem $(\mathcal{P}_{\mathrm{tra}})$ with non-degenerate multi-user/multi-antenna hybrid-RIS feasibility witnesses, and Lemma 1 global convex majorants (`FPow`, `FQua`, `FBilPos`, `FBilNeg`, `FQol`).
  - **Section III (`StaticBeamformingSubproblem`, `StaticLocationSlacks`, `StaticLocationConvexity`, `StaticRisSubproblem`, `StaticAlgorithm`)**: Transmit beamforming SCA subproblem, distance-explicit UAV location slack reformulation and sign-branched convex SCA subproblem, Hermitian quadratic RIS beamforming SCA subproblem, 3-block BCA--SCA sweep monotonicity/strict ascent (`staticAlgSweep_ascent`, `staticAlgSweep_strict_ascent`), and uniform Shannon--Hartley convergence (`staticAlg_convergence`, vanishing increments $\tau^{(i+1)} - \tau^{(i)} < \varepsilon$) under minimum link separation.
  - **Section IV (`MobileBeamformingSubproblem`, `MobileTrajectorySlacks`, `MobileTrajectoryConvexity`, `MobilePassiveRisSubproblem`, `MobileActiveRisSubproblem`, `MobileAlgorithm`)**: Continuous TDMA scheduling LP relaxation, closed-form MRT beamforming and active-RIS-constrained power allocation, distance-explicit trajectory slack and convex SCA subproblem, active/passive RIS decoupling with closed-form passive reflection phase optimality and Remark 1 active-gain non-optimality witness, convex active-RIS SCA subproblem, and 4-block BCA--SCA sweep monotonicity/strict ascent and convergence (`mobileAlg_convergence`, with closed-form beamforming and passive-phase updates applying under single-UE-per-slot schedule support `hSlot`).
- **Convergence & Simulation Notes**: Following Sections III-D and IV-E of the source paper, `staticAlg_convergence` and `mobileAlg_convergence` prove feasibility invariance, monotone nondecreasing max-min rate, convergence to the supremum, and vanishing step increments $\tau^{(i+1)} - \tau^{(i)} < \varepsilon$ (the source paper establishes monotone objective convergence rather than global optimality or KKT stationarity, and gives informal big-$\mathcal{O}$ interior-point arithmetic complexity estimates; Section V reports YALMIP/MOSEK numerical simulation plots and tables).
- **Statement Discrepancies**: Eleven minor typographical, indexing, or structural discrepancies in `arXiv:2306.14008v1` are documented and repaired in the formalization with verified Lean counterexamples and witnesses in `## Formalization Notes`.

## Module Organization

| Module | Paper Section(s) | Core Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2306_14008.lean`](Papers/arxiv_2306_14008/) | Sections II–IV | Root export module for `Papers.arxiv_2306_14008` |
| [`SystemModel.lean`](Papers/arxiv_2306_14008/SystemModel.lean) | Section II-A, II-B | Hybrid RIS matrices, air-ground channels, `StaticNetwork`, `staticSinr`, `staticRisPower` |
| [`ProblemFormulation.lean`](Papers/arxiv_2306_14008/ProblemFormulation.lean) | Section II-B (`(P_loc)`, `(P_tra)`) | Epigraph problems, `MobileNetwork`, `IsStaticFeasible`, `IsMobileFeasible`, witnesses |
| [`ApproximationLemma.lean`](Papers/arxiv_2306_14008/ApproximationLemma.lean) | Section II-C (Lemma 1) | `fPow`/`FPow`, `fQua`/`FQua`, `fBil`/`FBilPos`/`FBilNeg`, `fQol`/`FQol`, counterexamples |
| [`StaticBeamformingSubproblem.lean`](Papers/arxiv_2306_14008/StaticBeamformingSubproblem.lean) | Section III-A | Stacked beamformer PSD quadratic forms, `IsStaticBfApproxFeasible`, soundness/tightness/convexity |
| [`StaticLocationSlacks.lean`](Papers/arxiv_2306_14008/StaticLocationSlacks.lean) | Section III-B (`eq_ahat`, `eq_acheck`) | Distance-explicit coefficients `locCoeff0`–`locCoeff2`, `StaticLocSlacks`, slack soundness |
| [`StaticLocationConvexity.lean`](Papers/arxiv_2306_14008/StaticLocationConvexity.lean) | Section III-B (`subprob_loc_1`) | `locNumMajorant`, `locDenMajorant`, `IsStaticLocApproxFeasible`, joint convexity, formalization notes |
| [`StaticRisSubproblem.lean`](Papers/arxiv_2306_14008/StaticRisSubproblem.lean) | Section III-C (`subprob_ris_loc_1`) | Hermitian RIS matrices `risNumMatrix`/`risDenMatrix`/`risPowerMatrix`, `IsStaticRisApproxFeasible` |
| [`StaticAlgorithm.lean`](Papers/arxiv_2306_14008/StaticAlgorithm.lean) | Section III-D (Algorithm 1) | `StaticIterate`, 3-block `IsStaticAlgSweep`, `staticAlg_convergence`, witnesses & Step 5 formalization note |
| [`MobileBeamformingSubproblem.lean`](Papers/arxiv_2306_14008/MobileBeamformingSubproblem.lean) | Sections IV-A, IV-B | `IsMobileSchedApproxFeasible`, `mrtBeamformer`, `optimalSlotPower`, counterexample |
| [`MobileTrajectorySlacks.lean`](Papers/arxiv_2306_14008/MobileTrajectorySlacks.lean) | Section IV-C (`def_f_hat`) | `mobileTrajC0`–`mobileTrajC3`, `MobileTrajSlacks`, `mobileTrajSlacks_sound`, `c_{3,n}[t]` formalization note |
| [`MobileTrajectoryConvexity.lean`](Papers/arxiv_2306_14008/MobileTrajectoryConvexity.lean) | Section IV-C (`prob_trajectory_1`) | `IsTrajInvPowBound`, `mobileTrajChannelMajorant`, `IsMobileTrajApproxFeasible`, joint convexity |
| [`MobilePassiveRisSubproblem.lean`](Papers/arxiv_2306_14008/MobilePassiveRisSubproblem.lean) | Section IV-D (`problem_phi`) | Active/passive decoupling, `optimalPassiveCoeff`, Remark 1 passive optimality & active witness |
| [`MobileActiveRisSubproblem.lean`](Papers/arxiv_2306_14008/MobileActiveRisSubproblem.lean) | Section IV-D (`problem_psi_1`) | Repaired `mobileActiveNoiseMatrix`, `IsMobileActiveRisApproxFeasible`, soundness/convexity |
| [`MobileAlgorithm.lean`](Papers/arxiv_2306_14008/MobileAlgorithm.lean) | Section IV-E (Algorithm 2) | `MobileIterate`, 4-block `IsMobileAlgSweep`, `mobileAlg_convergence`, witnesses |

Reusable, paper-independent convex majorization (`powerMajorant`, `negNormSqMajorant`, `posBilinearMajorant`, `negBilinearMajorant`, `quadOverLinMajorant`, `quadOverLinMatrixMajorant`, `logLinearMajorant`) and tight inner-approximation BCA--SCA (`IsTightMajorantOn`, `IsTightMinorantOn`, `bca_three_block_ascent`, `bca_four_block_ascent`, `bca_seq_tendsto_of_step`) theorems live in `PaperLib/Optimization/SuccessiveConvex/Majorants.lean` and `PaperLib/Optimization/SuccessiveConvex/InnerApprox.lean`.
