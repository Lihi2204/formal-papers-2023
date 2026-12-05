# Formalization of `arXiv:2308.04203`

Lean 4 formalization of **Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras** by Jules Anithéou, Sylvain Attan, and Kinvi Kangni (`arXiv:2308.04203v1`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization adjustments observed in Jules Anithéou, Sylvain Attan, and Kinvi Kangni, *Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras* (`arXiv:2308.04203v1`), together with the corresponding Lean counterexamples and amended statements in `namespace Papers.arxiv_2308_04203`.

---

### 1. Example 2.5 and Example 4.3: Structure constants of $\mathcal{A}_1$

- **Source statement**: On the $3$-dimensional vector space $A = \operatorname{span}(e_1, e_2, e_3)$, Example 2.5 defines $\alpha(e_1) = e_1$, $\alpha(e_2) = 2e_2$, $\alpha(e_3) = 2e_3$ with nonzero products $e_2 \ast e_2 = e_3$, $e_2 \ast e_3 = e_3 \ast e_2 = 2e_1$, and $e_3 \ast e_3 = 2e_3$, and states that $\mathcal{A}_1 = (A, \ast, \alpha)$ is a Hom-Jacobi-Jordan algebra; Example 4.3 reuses $\mathcal{A}_1$ to compute $1$-cocycles and $1$-coboundaries.
- **Note**: When $\operatorname{char}(\mathbb{K}) \neq 2$, $\alpha(e_2 \ast e_2) = \alpha(e_3) = 2e_3$ whereas $\alpha(e_2) \ast \alpha(e_2) = (2e_2) \ast (2e_2) = 4e_3$, so multiplicativity fails; moreover the Hom-Jacobian does not vanish identically (for example, $J_\alpha(e_2, e_2, e_2) = 3(e_2 \ast e_2) \ast \alpha(e_2) = 3(e_3 \ast 2e_2) = 12e_1 \neq 0$ when $\operatorname{char}(\mathbb{K}) \neq 3$). When $\operatorname{char}(\mathbb{K}) = 2$, $\alpha(e_2) = \alpha(e_3) = 0$ and $2e_1 = 2e_3 = 0$, so the algebra is degenerate.
- **Lean verification**:
  - Counterexample: `exampleA1_not_homJacobiJordan` in [`Basic.lean`](Papers/arxiv_2308_04203/Basic.lean) proves `¬ ∃ H, H.mul = exampleA1Mul K ∧ H.twist = exampleA1Twist K ∧ IsHomJacobiJordan H` whenever `(2 : K) ≠ 0`.
  - Valid replacement: `validExample3D` and `validExample3D_isHomJacobiJordan` in [`Basic.lean`](Papers/arxiv_2308_04203/Basic.lean) provide a genuine $3$-dimensional regular non-abelian Hom-Jacobi-Jordan algebra ($e_1 \ast e_1 = e_2$, $\alpha(e_1) = e_1$, $\alpha(e_2) = e_2$, $\alpha(e_3) = 2e_3$, all other basis products zero) that supports non-trivial cohomology in Section 4 (`validExample3D_coboundaryOne_lt_cocycleOne` in [`ZigzagCohomology.lean`](Papers/arxiv_2308_04203/ZigzagCohomology.lean)).

---

### 2. Proposition 2.14: Carrier and invariance for extended representations

- **Source statement**: Given a representation $(V, \rho, \phi)$ of $(A, \ast, \alpha)$ and a linear map $D : A \to V$, Proposition 2.14 forms $V_D := V + \mathbb{K} D$ with $\tilde{\phi}(u + rD) := \phi(u) + r\phi D$ and $\tilde{\rho}(x)(u + rD) := \rho(x)u + r\rho(x)D$, and states that $(V_D, \tilde{\rho}, \tilde{\phi})$ is a representation of $(A, \ast, \alpha)$.
- **Note**: Because $V$ and $\operatorname{Hom}_{\mathbb{K}}(A, V)$ live in different ambient spaces and because $\phi \circ D$ and $\rho(x) \circ D$ need not remain scalar multiples of $D$ for an arbitrary linear map $D : A \to V$, the formulas for $\tilde{\phi}$ and $\tilde{\rho}$ do not close on a $1$-dimensional extension $V \oplus \mathbb{K} D$ without invariance conditions. The construction is well-defined either on the full operator extension $V \times (A \to_{\mathbb{K}} V)$, or on the $1$-dimensional extension $V \times \mathbb{K}$ when $\phi \circ D = c_\phi D$ and $\rho(x) \circ D = c_\rho(x) D$ satisfy the twist-commutation and representation identities.
- **Lean verification**:
  - Operator-space extension: `homExtHomModule`, `homExtRep`, and `instIsHomJacobiJordanRepHomExt` in [`Basic.lean`](Papers/arxiv_2308_04203/Basic.lean) formalize the representation on `V × (A →ₗ[K] V)` with twist `(u, f) ↦ (φ u, φ ∘ₗ f)` and action `x • (u, f) = (ρ(x) u, ρ(x) ∘ₗ f)`.
  - One-dimensional invariant-subspace extension: `linExtHomModule`, `linExtRep`, and `isHomJacobiJordanRep_linExtRep` in [`Basic.lean`](Papers/arxiv_2308_04203/Basic.lean) formalize the representation on `V × K` under the explicit invariance hypotheses `hcomm : ∀ x, cφ * cρ x = cρ (H.twist x) * cφ` and `hmul : ∀ x y, cρ (H.mul x y) * cφ = -cρ (H.twist x) * cρ y - cρ (H.twist y) * cρ x`.

---

### 3. Proposition 3.5 and Remark 3.7(1): Missing factor of $2$

- **Source statement**: For $D_1 \in \mathrm{ADer}_{\alpha^k}(A)$ and $D_2 \in \mathrm{ADer}_{\alpha^s}(A)$, Proposition 3.5 states that $\{D_1, D_2\} \in \mathrm{ADer}_{\alpha^{k+s}}(A)$ if and only if
  $$2\{D_1, D_2\}(u \ast v) = (\alpha^s \circ D_1)(u) \ast (\alpha^k \circ D_2)(v) + (\alpha^k \circ D_2)(u) \ast (\alpha^s \circ D_1)(v).$$
  Remark 3.7(1) repeats the same condition for $D_1 \in \mathrm{Der}_{\alpha^k}(A)$ and $D_2 \in \mathrm{Der}_{\alpha^s}(A)$.
- **Note**: In the proof of Proposition 3.5, the cross terms $(\alpha^s \circ D_1)(u) \ast (\alpha^k \circ D_2)(v) + (\alpha^k \circ D_2)(u) \ast (\alpha^s \circ D_1)(v)$ appear **twice** (once from $D_1 D_2(u \ast v)$ and once from $D_2 D_1(u \ast v)$), so the right-hand side of the characterization requires a factor of $2$:
  $$2\{D_1, D_2\}(u \ast v) = 2\bigl((\alpha^s \circ D_1)(u) \ast (\alpha^k \circ D_2)(v) + (\alpha^k \circ D_2)(u) \ast (\alpha^s \circ D_1)(v)\bigr).$$
- **Lean verification**:
  - Counterexample: `prop35Counterexample` in [`Derivations.lean`](Papers/arxiv_2308_04203/Derivations.lean) constructs an explicit $3$-dimensional Hom-Jacobi-Jordan algebra over any field with `(2 : K) ≠ 0` and two $\alpha^0$-antiderivations $D_1, D_2$ whose anti-commutator $\{D_1, D_2\}$ is an $\alpha^0$-antiderivation while the unscaled identity fails.
  - Amended statements: `isAlphaPowAntiDerivation_antiBracket_iff` (Proposition 3.5) and `isAlphaPowAntiDerivation_antiBracket_der_iff` (Remark 3.7(1)) in [`Derivations.lean`](Papers/arxiv_2308_04203/Derivations.lean) prove the exact equivalence with the factor of $2$ included.

---

### 4. Theorem 4.2: Degree $n \ge 3$ failure on general $\alpha$-skew-symmetric cochains and missing $\alpha$ in proof

- **Source statement**: Theorem 4.2 states that $d^n_\rho \circ \delta^{n-1}_\rho = 0$ on $A^{n-1}_{\alpha,\phi}(A, V)$ for all $n \ge 1$. In the proof, the four-index sum writes
  $$f\bigl(x_i \ast x_j,\, \alpha(x_k) \ast \alpha(x_l),\, \alpha(x_1), \dots, \widehat{\alpha(x_i)}, \dots, \widehat{\alpha(x_j)}, \dots, \widehat{\alpha(x_k)}, \dots, \widehat{\alpha(x_l)}, \dots, \alpha(x_{n+1})\bigr).$$
- **Note**:
  1. In the four-index sum of the proof, the first argument of $f$ requires $\alpha(x_i \ast x_j)$ rather than $x_i \ast x_j$.
  2. More fundamentally, for $n \ge 3$, each unordered partition into two disjoint pairs $\{\{i, j\}, \{k, l\}\}$ appears twice with opposite signs, requiring $f(\alpha(x_k \ast x_l), \alpha(x_i \ast x_j), \dots) = -f(\alpha(x_i \ast x_j), \alpha(x_k \ast x_l), \dots)$ to cancel. On $A^{n-1}_{\alpha,\phi}(A, V)$, $\alpha$-skew-symmetry only yields $f(\alpha(u), \alpha(v), \dots) = -f(v, \alpha^2(u), \dots)$, so $d^n_\rho \circ \delta^{n-1}_\rho = 0$ holds unconditionally for $n = 1, 2$ but **fails** for $n \ge 3$ unless $f$ is also skew-symmetric in its arguments ($f(\dots, u, v, \dots) = -f(\dots, v, u, \dots)$).
- **Lean verification**:
  - Counterexample: `theorem42_degree3_counterexample` in [`ZigzagCohomology.lean`](Papers/arxiv_2308_04203/ZigzagCohomology.lean) constructs a $5$-dimensional regular Hom-Jacobi-Jordan algebra $A = \operatorname{span}(e_1, \dots, e_5)$ over any field with `(2 : K) ≠ 0` ($e_1 \ast e_1 = 2e_3$, $e_1 \ast e_2 = e_4$, $e_3 \ast e_2 = e_5$, $e_4 \ast e_1 = e_5$, $\alpha = \operatorname{diag}(-1, 1, 1, -1, 1)$) and an $\alpha$-skew-symmetric $2$-cochain $f \in A^2_{\alpha,-\mathrm{id}}(A, \mathbb{K})$ ($f(e_4, e_5) = f(e_5, e_4) = 1$) for which $(d^3_0 \delta^2_0 f)(e_1, e_1, e_2, e_4) = 4 \neq 0$.
  - Valid degree-$1, 2$ and repaired degree-$3$ statements: `dCoboundary_comp_deltaCoboundary_one`, `dCoboundary_comp_deltaCoboundary_two`, and `dCoboundary_comp_deltaCoboundary_three` (under skew-symmetry of $f$) in [`ZigzagCohomology.lean`](Papers/arxiv_2308_04203/ZigzagCohomology.lean).

---

### 5. Example 4.4(1): Swapped $Z^1_{\alpha,\phi}(A, \mathbb{K})$ and $B^1_{\alpha,\phi}(A, \mathbb{K})$

- **Source statement**: On the $2$-dimensional Hom-Jacobi-Jordan algebra $A = \operatorname{span}(e_1, e_2)$ with $\alpha(e_1) = e_1 + e_2$, $\alpha(e_2) = e_2$, $e_1 \ast e_1 = e_2$, and trivial $1$-dimensional representation $(V, \rho, \phi) = (\mathbb{K}, 0, \mathrm{id}_{\mathbb{K}})$, Example 4.4(1) states that $B^1_{\alpha,\phi}(A, \mathbb{K})$ is spanned by $\{(1\;\;0)\}$ and $Z^1_{\alpha,\phi}(A, \mathbb{K}) = \{0\}$.
- **Note**: Since $\rho = 0$, every $0$-coboundary $\delta^0_\rho(m)(x) = \rho(x)m$ vanishes identically, so $B^1_{\alpha,\phi}(A, \mathbb{K}) = \{0\}$. Conversely, a linear functional $f = (a\;\;b)$ satisfies $f \circ \alpha = \phi \circ f = f$ iff $a + b = a$, i.e., $b = 0$, and $d^1_\rho f = 0$ holds automatically because $\rho = 0$, so $Z^1_{\alpha,\phi}(A, \mathbb{K})$ is $1$-dimensional spanned by $\{(1\;\;0)\}$. (The quotient $H^1_{\alpha,\phi}(A, \mathbb{K})$ remains $1$-dimensional spanned by $\{(1\;\;0)\}$.)
- **Lean verification**: `example44_part1_cocycle_eq` and `example44_part1_coboundary_eq_bot` in [`ZigzagCohomology.lean`](Papers/arxiv_2308_04203/ZigzagCohomology.lean) formalize both exact spaces and confirm $H^1_{\alpha,\phi}(A, \mathbb{K}) \cong \mathbb{K}$.

---

### 6. Section 5.1: Sign in the $1$-cocycle equation for a relative Rota-Baxter operator

- **Source statement**: At the end of Section 5.1, the paper states that $f \in C^1_{\phi,\alpha}(V, A)$ is closed if and only if
  $$\alpha(T(u)) \ast f(v) + \alpha(T(v)) \ast f(u) - T\bigl(\rho(f(u))(\phi(v)) + \rho(f(v))(\phi(u))\bigr) - f\bigl(\rho(T(u))(v) + \rho(T(v))(u)\bigr) = 0.$$
- **Note**: By definition of $d^1_{\rho_T}$ in Section 5.1,
  $$(d^1_{\rho_T} f)(u, v) = \rho_T(\phi(u))f(v) + \rho_T(\phi(v))f(u) + f(u \ast_T v),$$
  where $\rho_T(\phi(u))f(v) = \alpha(T(u)) \ast f(v) - T(\rho(f(v))\phi(u))$ and $u \ast_T v = \rho(T(u))v + \rho(T(v))u$. Hence the final term carries a **$+$** sign (`+ f(ρ(T(u))(v) + ρ(T(v))(u))`), whereas the linear deformation derivation equation in Section 5.2 carries a **$-$** sign because linear deformations are governed by $\phi^0$-derivations rather than $\phi$-antiderivations.
- **Lean verification**: `mem_rbCocycleOne_iff` in [`RotaBaxterLinearDef.lean`](Papers/arxiv_2308_04203/RotaBaxterLinearDef.lean) proves the exact equivalence with the corrected $+$ sign.

---

### 7. Example 5.22: Equivalence of formal deformations on the $1$-dimensional zero-twist algebra

- **Source statement**: For $A = \operatorname{span}\{e\}$ with $\mu(e, e) = e$ and $\alpha = 0$, and two truncated formal deformations $\mu_t = \sum_{i=0}^p \mu_i t^i$ and $\mu'_t = \sum_{j=0}^q \mu'_j t^j$ with $\mu_0 = \mu'_0 = \mu$, Example 5.22 states that $\mu_t$ and $\mu'_t$ are equivalent if and only if $p = q$.
- **Note**: Because $\alpha = 0$, the commutation condition $\phi_t(\alpha(x)) = \alpha(\phi_t(x))$ imposes no constraint on $\phi_t = \sum_{k \geq 0} a_k t^k \operatorname{id}_A$ ($a_0 = 1$). Solving $\sum_{i+j=s} a_i c_j = \sum_{i+j+k=s} c'_j a_i a_k$ recursively for $a_s$ (using $a_0 = c_0 = c'_0 = 1$, where the right-hand side contains $2 c'_0 a_0 a_s = 2 a_s$ while the left-hand side contains $a_s c_0 = a_s$) uniquely determines $a_s$ for every $s \geq 1$. Consequently, **all** formal deformations of $(A, \mu, 0)$ are equivalent, regardless of $p$ and $q$.
- **Lean verification**: `example521Deform_equiv` and `example521_counterexample` in [`FormalRigidity.lean`](Papers/arxiv_2308_04203/FormalRigidity.lean) construct the explicit formal equivalence $\phi_t$ for arbitrary coefficient sequences $(c_i), (c'_j)$ with $c_0 = c'_0 = 1$, and exhibit an order-$0$ deformation ($p = 0$) equivalent to an order-$1$ deformation ($q = 1$).

---

### 8. Theorem 5.24 (first sentence): Leading cocycle of an equivalent deformation

- **Source statement**: Theorem 5.24 states that for any formal deformation $(\mu_t)_{t \geq 0}$ of a regular Hom-Jacobi-Jordan algebra $(A, \mu, \alpha)$, there exists an equivalent formal deformation $(\mu'_t)_{t \geq 0}$ such that $\mu'_1 \in Z^2_{\alpha}(A, A)$ and $\mu'_1 \notin B^2_{\alpha}(A, A)$ (followed by the rigidity corollary when $H^2_{\alpha}(A, A) = \{0\}$).
- **Note**: By the degree-$1$ equivalence identity in Section 5.3, any equivalent deformation satisfies $\mu'_1 - \mu_1 = \delta^1_{-1}(\phi_1) \in B^2_{\mathrm{ad}_{-1}}(A, A)$. Therefore, whenever $\mu_1 \in B^2_{\mathrm{ad}_{-1}}(A, A)$ (in particular, for the trivial deformation or whenever $H^2_{\mathrm{ad}_{-1}}(A, A) = \{0\}$), every equivalent deformation also has $\mu'_1 \in B^2_{\mathrm{ad}_{-1}}(A, A)$, making the first sentence false. The valid statement is a dichotomy: either $(\mu_t)$ is equivalent to the trivial deformation, or there exists $r \geq 1$ and an equivalent deformation $(\mu'_t)$ whose first nonzero term $\mu'_r$ satisfies $\mu'_r \in Z^2_{\mathrm{ad}_{-1}}(A, A) \setminus B^2_{\mathrm{ad}_{-1}}(A, A)$.
- **Lean verification**:
  - Counterexamples: `theorem523_part1_counterexample` and `theorem523_part1_counterexample_punit` in [`FormalRigidity.lean`](Papers/arxiv_2308_04203/FormalRigidity.lean).
  - Amended theorem and rigidity corollary: `formalDeform_equiv_trivial_or_noncoboundary_lead` and `formalDeform_trivial_of_subsingleton_H2` in [`FormalRigidity.lean`](Papers/arxiv_2308_04203/FormalRigidity.lean).

## Source & Attribution

- **Title**: *Deformations of relative Rota-Baxter operators on Hom-Jacobi-Jordan algebras*
- **Author(s)**: Jules Anithéou, Sylvain Attan, Kinvi Kangni
- **Copyright**: Copyright © 2023 Jules Anithéou, Sylvain Attan, Kinvi Kangni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04203 (`arXiv:2308.04203v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2308_04203` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Covered Sections**: Sections 2, 3, 4, and 5 (Subsections 5.1–5.4) of `arXiv:2308.04203v1`.
- **Cochain Complex Boundary Scope**: In Section 4, the zigzag coboundary identities $d^n_\rho \circ \delta^{n-1}_\rho = 0$ (Theorem 4.2) are proved in degrees $n = 1, 2$ and in degree $n = 3$ for skew-symmetric $2$-cochains (`dCoboundary_comp_deltaCoboundary_three`), covering all low-degree cohomology ($H^0$, $H^1$) and deformation/extension applications ($H^2$, $H^3$) in the paper. As documented in `## Formalization Notes` (Item 4), the unrestricted degree-$3$ identity fails on general $\alpha$-skew-symmetric $2$-cochains (`theorem42_degree3_counterexample`).
- **Source Discrepancies**: Eight formula, carrier, sign, or statement discrepancies in `arXiv:2308.04203v1` are documented in `## Formalization Notes` together with Lean counterexamples and amended theorems.

## Module Overview

All declarations live in `namespace Papers.arxiv_2308_04203` and are re-exported by [`Papers/arxiv_2308_04203.lean`](Papers/arxiv_2308_04203/).

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Basic results) | [`Basic.lean`](Papers/arxiv_2308_04203/Basic.lean) | `homJacobian`, `IsHomJacobiJordan`, `IsRegular`, tensor and current Hom-Jacobi-Jordan algebras (Props. 2.6–2.7), `IsHomIdeal`, `homAnn` (Prop. 2.9), `IsHomJacobiJordanRep`, adjoint/ideal/trivial/product/extension representations (Props. 2.13–2.14) |
| Section 3 (Derivations) | [`Derivations.lean`](Papers/arxiv_2308_04203/Derivations.lean) | `IsAlphaPowDerivation`, `IsAlphaPowAntiDerivation`, `innerAntiDerivation` (Lem. 3.2), anti-commutator brackets and $\mathbb{Z}_2$-graded Lie algebra structure (Lem. 3.3, Props. 3.4–3.6, Rem. 3.7), representation-valued derivations |
| Section 4 (Zigzag cohomology) | [`ZigzagCohomology.lean`](Papers/arxiv_2308_04203/ZigzagCohomology.lean) | Symmetric and $\alpha$-skew multilinear cochains, coboundaries $d^n_\rho$ and $\delta^n_\rho$ (Lem. 4.1, Thm. 4.2 for $n = 1, 2$ and skew-symmetric $n = 3$, counterexample `theorem42_degree3_counterexample`), $H^0$ and $H^1$ characterizations, explicit cohomology examples (Ex. 4.4) |
| Section 4.3 (Central extensions & $\alpha^s$-adjoint) | [`CentralExtensions.lean`](Papers/arxiv_2308_04203/CentralExtensions.lean) | Central extensions `(A × K, μ_θ, α̃)` (Thm. 4.5, Prop. 4.6), $\alpha^s$-adjoint representations `alphaPowAdjointRep` (Def. 4.7, Lem. 4.8, Prop. 4.9) |
| Sections 5.1–5.2 (Relative Rota-Baxter operators & linear deformations) | [`RotaBaxterLinearDef.lean`](Papers/arxiv_2308_04203/RotaBaxterLinearDef.lean) | `IsRelRotaBaxter`, induced Hom-Jacobi-Jordan algebra and representation (Props. 5.2–5.3), cohomology of relative Rota-Baxter operators (Def. 5.4), linear deformations of operators and algebras (Thm. 5.8, Prop. 5.11), Nijenhuis operators (Thm. 5.10), morphisms and equivalences (Props. 5.14–5.16) |
| Section 5.3 (Formal deformations of algebras) | [`FormalDeformations.lean`](Papers/arxiv_2308_04203/FormalDeformations.lean) | `FormalAlgDeformation` (Def. 5.17, Ex. 5.19, Prop. 5.20), `FormalAlgDeformationEquiv` (Def. 5.21), cohomologous linear terms in $H^2_{\mathrm{ad}_{-1}}$ |
| Section 5.3 (Integrability & rigidity) | [`FormalRigidity.lean`](Papers/arxiv_2308_04203/FormalRigidity.lean) | Counterexample to Ex. 5.22, integrability of `2`-cocycles (Def. 5.23), step-by-step formal gauge conjugation, and cohomological rigidity when $H^2_{\mathrm{ad}_{-1}} = 0$ (Thm. 5.24 repair) |
| Section 5.4 (Formal deformations of relative Rota-Baxter operators) | [`FormalRBDeformations.lean`](Papers/arxiv_2308_04203/FormalRBDeformations.lean) | `FormalRBDeformation` (Def. 5.26, Rem. 5.27), `first_isRepDerivation`, and induced algebra deformations `toInducedAlgDeformation` (Prop. 5.28) |
