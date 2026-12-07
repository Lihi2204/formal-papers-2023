# Incidence Coalgebras: Automorphisms and Derivations (`arXiv:2312.05504v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the paper *Incidence Coalgebras: Automorphisms
and Derivations* by Piotr Krylov and Askar Tuganbaev (`arXiv:2312.05504v1`, submitted 9 December
2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 7, Proof of Lemma 7.2(1) (`main.tex`, line 397, `arXiv:2312.05504v1`)**:
   - **Source text**: For an arbitrary invertible function $h \in I(X, F)^\times$ (`main.tex` line 371) and elements $x \le s \le r \le t \le y$ in $X$, after expanding $\alpha_{xr}(s, r) \cdot \alpha_{ry}(r, t) = h^{-1}(x, s) h(r, r) h^{-1}(r, r) \cdot h(t, y)$, line 397 states: *"It remains to remark that $h(r, r) = 1 = h^{-1}(r, r)$, see [KryT23, Theorem 4.3]."*
   - **Mathematical note**: By [KryT23, Theorem 4.3], a function $h \in I(X, F)$ is invertible if and only if $h(r, r) \in F^\times$ for all $r \in X$ (equality $h(r, r) = 1$ holds over general fields only for the unitriangular subgroup $1 + M_1$, or when $F \cong \mathbb{F}_2$). Over any field $F$ with $|F| > 2$ and any nonempty locally finite poset $X$, scalar units such as $h = 2 \cdot 1_A \in I(\mathrm{Fin}\, 2, \mathbb{Q})^\times$ satisfy $h(0, 0) = 2 \ne 1$ and $h^{-1}(0, 0) = 1/2 \ne 1$ (`Papers.arxiv_2312_05504.exists_unit_diag_ne_one_counterexample` in `Papers/arxiv_2312_05504/Automorphisms.lean`).
   - **Resolution**: The statement of Lemma 7.2(1) itself requires no change and holds unconditionally for all $h \in I(X, F)^\times$, because the product $h(r, r) \cdot h^{-1}(r, r)$ equals the diagonal entry $(h h^{-1})(r, r) = 1_A(r, r) = 1$ (`Papers.arxiv_2312_05504.innerCoalgCoeff_mul` in `Papers/arxiv_2312_05504/Automorphisms.lean`).

## Source & Attribution

- **Title**: *Incidence Coalgebras: Automorphisms and Derivations*
- **Author(s)**: Piotr Krylov, Askar Tuganbaev
- **Copyright**: Copyright © 2023 Piotr Krylov, Askar Tuganbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.05504 (`arXiv:2312.05504v1` / `arXiv:2312.05504v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every numbered definition, lemma, proposition, theorem, and corollary in Chapters I–III
(Sections 2–12) of `arXiv:2312.05504v1` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero
conditional assumptions beyond the paper's standing hypotheses (a field $F$ and a locally finite
partially ordered set $X$). The two open questions posed at the end of Section 12 (`main.tex`
lines 739–743) are informal research questions asking for intrinsic characterizations of inner
coalgebra automorphisms and coderivations on arbitrary coalgebras without reference to $C^*$, and
make no mathematical assertions.

Reusable general foundations — the incidence coalgebra `IncidenceCoalgebra R X` over any
commutative semiring/ring, its `Coalgebra R` instance, the convolution-dual isomorphism
`IncidenceCoalgebra.convDualAlgEquiv` with Mathlib's `IncidenceAlgebra R X`, transpose functoriality
on coalgebra automorphisms and coderivations, and the semidirect/direct-sum structure theorems for
`Aut(I(X, F))` and `Der(I(X, R))` — live in
`PaperLib.Combinatorics.Enumerative.IncidenceCoalgebra` and
`PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.{Splitting, Automorphism, Derivation}`. All
paper-specific definitions, theorems, and concrete witnesses live inside
`namespace Papers.arxiv_2312_05504`.

## Section-to-Module Mapping

| Paper Location (`arXiv:2312.05504v1`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Chapter I, §2** (Lemmas 2.1, 2.2) | Convolution product on $C^*$; transpose anti-monomorphisms $\Gamma$ on $\mathrm{End}_F(C)$ and $\mathrm{Aut}_F(C)$; definition of $\mathrm{Co}(X, F)$ | `Papers.arxiv_2312_05504.DualAlgebras` (`convMul_apply_of_repr`, `gammaEndAntiHom`, `gammaEndAntiHom_injective`, `gammaLinearAutAntiHom`, `gammaLinearAutAntiHom_injective`) |
| **Chapter I, §3** (Proposition 3.1) | Mutually inverse algebra isomorphisms $\Phi : C^* \simeq_F A$ and $\Psi = \Phi^{-1}$; $\Phi^*$, $\Psi^*$, and $\Theta = \Phi^* \circ \Gamma$; pointwise formula $((\Theta(\varphi))(f))(x, y) = \Psi(f)(\varphi([x, y]))$ | `Papers.arxiv_2312_05504.DualAlgebras` (`phiAlgEquiv`, `psiAlgEquiv`, `phiStarEndEquiv`, `psiStarEndEquiv`, `thetaEndAntiHom`, `thetaEndAntiHom_injective`, `thetaEnd_apply_apply`, `psiAlgEquiv_apply_interval`, `thetaEnd_apply_of_sum_intervals`, `psiAlgEquiv_mul_apply_interval`) |
| **Chapter I, §4** (Prop 4.1, Def 4.2, Prop 4.3, Thm 4.4) | Splitting $A = L_1 \oplus M_1$, block algebra/bimodule isomorphisms $L_1 \simeq \prod_{x} R_x$ and $M_1 \simeq \prod_{x \ne y} M_{x, y}$, multiplicative systems, and $\mathrm{Aut}\, A = (\mathrm{In}_1(\mathrm{Aut}\, A) \rtimes \mathrm{Mult}\, A) \rtimes \mathrm{Aut}_A X$ | `Papers.arxiv_2312_05504.DualAlgebras` (`diagSubalgebraEquivPiBlockAlg`, `strictNonUnitalEquivOffDiagProduct`, `strictLeftLinearEquivOffDiagProduct`, `strictRightLinearEquivOffDiagProduct`, `isComplement'_innerOne_innerZero_autA`, `MultiplicativeSystem`, `multSystemEquivMultAutA`, `autIncidenceAlgebra_isComplement'`, `innerOne_mult_autA_isComplement'`, `autIncidenceAlgebraSemidirectEquiv`, `innerOneMultAutASemidirectEquiv`) |
| **Chapter II, §5** (Lemma 5.1) | Coalgebra automorphisms $\mathrm{Aut}\, C$ induce dual algebra automorphisms $\varphi^* \in \mathrm{Aut}\, C^*$ | `Papers.arxiv_2312_05504.Automorphisms` (`dualAlgEquiv_coalgAut`, `gammaCoalgAutAntiHom`, `gammaCoalgAutAntiHom_injective`) |
| **Chapter II, §6** (Propositions 6.1, 6.2) | Subgroups $\mathrm{Mult}\, C \simeq^* \mathrm{Mult}\, A$ and $\mathrm{Aut}_C X \simeq^* (\mathrm{Aut}_A X)^{\mathrm{op}}$ under $\Theta$; $\Theta \circ q = p$ and $\Gamma \circ q = \Psi^* \circ p$ | `Papers.arxiv_2312_05504.Automorphisms` (`thetaAutAntiHom`, `multCoalgAut`, `multCoalgAutSubgroup`, `multCoalgEquivMultAlg`, `coalgOrderAutHom`, `coalgOrderAutSubgroup`, `theta_comp_coalgOrderAutHom`, `coalgOrderAutEquivAlgOrderAut`, `gamma_comp_coalgOrderAutHom`) |
| **Chapter II, §7** (Def 7.1, Lemma 7.2, Prop 7.3, Cors 7.4–7.5) | Inner coalgebra automorphisms $\mathrm{In}(\mathrm{Aut}\, C)$, coefficients $\alpha_{x, y}(s, t) = h^{-1}(x, s) h(t, y)$, explicit formula $\nu_h$, $\mathrm{In}(\mathrm{Aut}\, C) \simeq^* (\mathrm{In}(\mathrm{Aut}\, A))^{\mathrm{op}}$, and $\mathrm{In}(\mathrm{Aut}\, C) = \mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{In}_0(\mathrm{Aut}\, C)$ | `Papers.arxiv_2312_05504.Automorphisms` (`IsInnerCoalgAut`, `innerCoalgAutSubgroup`, `innerCoalgCoeff`, `innerCoalgCoeff_mul`, `sum_innerCoalgCoeff_eq_zero_of_lt`, `innerCoalgCoeff_self`, `sum_innerCoalgCoeff_diag_eq_zero_of_lt`, `unitToInnerCoalgAut`, `theta_unitToInnerCoalgAut`, `unitToInnerCoalgAut_mem_innerCoalgAut`, `innerCoalgAutAntiEquiv`, `isComplement'_innerOne_innerZero_coalgAut`, `semidirectInnerCoalgAutEquiv`) |
| **Chapter II, §8** (Theorem 8.1) | Semidirect decomposition $\mathrm{Aut}\, C = (\mathrm{In}(\mathrm{Aut}\, C) \cdot \mathrm{Mult}\, C) \rtimes \mathrm{Aut}_C X = (\mathrm{In}_1(\mathrm{Aut}\, C) \rtimes \mathrm{Mult}\, C) \rtimes \mathrm{Aut}_C X$ and group anti-isomorphism $\Theta : \mathrm{Aut}\, C \simeq^* (\mathrm{Aut}\, A)^{\mathrm{op}}$ | `Papers.arxiv_2312_05504.Automorphisms` (`thetaAutAntiEquiv`, `innerOne_sup_mult_coalgAut_eq`, `isComplement'_innerOne_mult_coalgAut`, `isComplement'_innerMult_order_coalgAut`, `semidirectCoalgAutEquiv`, `semidirectInnerOneMultCoalgAutEquiv`, `chapterII_nonvacuity_witness`) |
| **Chapter III, §9** (Cor 9.1, Lemma 9.2, Def 9.3, Prop 9.4, Thm 9.5) | Lower-triangular matrix blocks of $d \in \mathrm{Der}\, A$, $\mathrm{In}(\mathrm{Der}\, A) = \mathrm{In}_0(\mathrm{Der}\, A) \oplus \mathrm{In}_1(\mathrm{Der}\, A)$, additive systems, and $\mathrm{Der}\, A = \mathrm{In}_1(\mathrm{Der}\, A) \oplus \mathrm{Add}\, A$ | `Papers.arxiv_2312_05504.Derivations` (`der_upperRight_zero`, `der_eq_lower_triangular`, `derAlpha_is_derivation`, `derBeta_is_derivation`, `derDelta_is_bimoduleDerivation`, `derBeta_left_smul_of_delta_eq_zero`, `derBeta_right_smul_of_delta_eq_zero`, `isCompl_innerZero_innerOne_derA`, `AdditiveSystem`, `addSystemEquivAddDerA`, `isCompl_innerOne_addDerA`, `derIncidenceAlgebraDirectSumEquiv`) |
| **Chapter III, §10** (Def 10.1, Lemma 10.2, Prop 10.3) | Coderivation space $\mathrm{Der}\, C$, dual derivation map $\Gamma : \mathrm{Der}\, C \to \mathrm{Der}\, C^*$, $\Theta : \mathrm{Der}\, C \to \mathrm{Der}\, A$, and additive coderivations $\mathrm{Add}\, C \simeq_F \mathrm{Add}\, A$ | `Papers.arxiv_2312_05504.Derivations` (`IsCoalgDerivation`, `coalgDerSubmodule`, `dualConvMap_mem_der_of_coalgDer`, `gammaCoalgDerLinearMap`, `thetaDerLinearMap`, `addCoalgDer`, `addCoalgDerSubmodule`, `addCoalgDerEquivAddAlgDer`) |
| **Chapter III, §11** (Def 11.1, Prop 11.2, Cors 11.3–11.4) | Inner coderivations $\mathrm{In}(\mathrm{Der}\, C)$, explicit formula $\nu_g$, $\mathrm{In}(\mathrm{Der}\, C) \simeq_F \mathrm{In}(\mathrm{Der}\, A)$, and $\mathrm{In}(\mathrm{Der}\, C) = \mathrm{In}_0(\mathrm{Der}\, C) \oplus \mathrm{In}_1(\mathrm{Der}\, C)$ | `Papers.arxiv_2312_05504.Derivations` (`IsInnerCoalgDer`, `innerCoalgDerSubmodule`, `toInnerCoalgDer`, `isCoalgDerivation_toInnerCoalgDerLinearMap`, `theta_toInnerCoalgDer`, `innerCoalgDerEquivInnerAlgDer`, `isCompl_innerZero_innerOne_coalgDer`) |
| **Chapter III, §12** (Theorem 12.1) | Direct-sum decomposition $\mathrm{Der}\, C = \mathrm{In}(\mathrm{Der}\, C) + \mathrm{Add}\, C = \mathrm{In}_1(\mathrm{Der}\, C) \oplus \mathrm{Add}\, C$ and $F$-linear isomorphism $\Theta : \mathrm{Der}\, C \simeq_F \mathrm{Der}\, A$ | `Papers.arxiv_2312_05504.Derivations` (`innerCoalgDer_sup_addCoalgDer_eq_top`, `isCompl_innerOne_addCoalgDer`, `coalgDerDirectSumEquiv`, `thetaDerLinearEquiv`, `chapterIII_nonvacuity_witness`) |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2312_05504'
```
