# Quantum Reference Frames on Finite Homogeneous Spaces (`arXiv:2302.05354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum Reference Frames on Finite Homogeneous Spaces*
(`arXiv:2302.05354v1`) by Jan Głowacki, Leon Loveridge, and James Waldron, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled source of Jan Głowacki, Leon
Loveridge, and James Waldron, *Quantum Reference Frames on Finite Homogeneous Spaces*
(`arXiv:2302.05354v1`, `file.tex`), together with the repaired
statements and Lean 4 counterexamples formalized under standard Lean axioms in
`Papers/arxiv-2302.05354/`.

---

### 1. Missing Normalisation Factor in Coherent-State Recovery of $E_g$ (`file.tex`, line 713)

- **Compiled location**: `arXiv:2302.05354v1`, Section 3.4 (*Coherent states*), `file.tex`,
  line 713:
  $$E_g = \frac{1}{|H|} |\tilde{E}_g\rangle\langle\tilde{E}_g| = |gH\rangle\langle gH|.$$
- **Note**: By definition (`file.tex`, lines 583, 672, and 677), the coherent state vector
  is $\tilde{E}(g) = \delta_{gH} = |gH\rangle$ and the pullback POVM effect is
  $E_g = \frac{1}{|H|} P_{gH} = \frac{1}{|H|} |gH\rangle\langle gH|$ (consistent with line 677,
  $|gH\rangle\langle gH| = |H| E_g$, and line 708,
  $E_g = \frac{1}{|H|} |gH\rangle\langle gH|$). In line 713, the second equality omits the factor
  $\frac{1}{|H|}$, which fails whenever the stabiliser $H = G_x$ is nontrivial ($|H| > 1$, i.e.
  on every non-principal homogeneous space): $\|E_g\| = \frac{1}{|H|} < 1 = \||gH\rangle\langle gH|\|$.
- **Counterexample in Lean**: `Papers.arxiv_2302_05354.erratum_sec34_pullbackPOVM_ne_pureProj_coherentVec`
  (`Papers/arxiv-2302.05354/Errata.lean`) proves that for $G = S_3$ acting transitively on
  $X = \mathrm{Fin}\;3$ with base point $x = 2$ ($|H| = 2$),
  `pullbackPOVM G x g ≠ pureProj (coherentVec G x g)` for every $g \in S_3$.
- **Amended statement in Lean**:
  `Papers.arxiv_2302_05354.pullbackPOVM_eq_smul_pureProj_coherentVec` and
  `Papers.arxiv_2302_05354.pullbackPOVM_eq_smul_ketBra_coherentVec`
  (`Papers/arxiv-2302.05354/CoherentStates.lean`) prove
  $$E_g = \frac{1}{|H|} |\tilde{E}_g\rangle\langle\tilde{E}_g| = \frac{1}{|H|} |gH\rangle\langle gH|,$$
  paired with `pureProj_coherentVec_eq_card_smul_pullbackPOVM` proving
  $|gH\rangle\langle gH| = |H| E_g$.

---

### 2. Summation Domain and Factor-Permutation Indexing in Section 3.5 (`file.tex`, lines 760–762 & 769–771)

- **Compiled location**: `arXiv:2302.05354v1`, Section 3.5 (*Example: Permutations*), `file.tex`,
  lines 760–762 and 769–771:
  $$\yen_n(A) = \sum_{\sigma \in S_{n-1}} A_{\sigma^i(1)} \otimes \cdots \otimes A_{\sigma^i(n)} \otimes P_{\sigma^i(1)}$$
  and
  $$(\Gamma_{P_i} \circ \yen_n)(A_1 \otimes \cdots \otimes A_n) = A_{\sigma^i(1)} \otimes \cdots \otimes A_{\sigma^i(n)}.$$
- **Note**:
  1. By Proposition 2 (`file.tex`, line 432), $\yen_n(A)$ sums over a set of left coset
     representatives of the stabiliser $G_n = S_{n-1}$ in $S_n$ (indexed by $i \in \{1, \dots, n\}$
     with coset representative $\tau_i \in S_n$ satisfying $\tau_i(n) = i$ and frame projection
     $P_{\tau_i(n)} = P_i$), rather than summing over $\sigma \in S_{n-1}$ with an unbound
     superscript $i$ and frame projection $P_{\sigma^i(1)}$. In particular, for every
     $\sigma \in S_{n-1}$, $\sigma(1) \ne n$, so any sum of $P_{\sigma(1)}$ over $\sigma \in S_{n-1}$
     has zero $P_n$-component, contradicting unitality $\yen_n(\mathbb{I}) = \mathbb{I}$.
  2. Under the unitary factor-permutation representation
     $U(\tau)(v_1 \otimes \cdots \otimes v_n) = v_{\tau^{-1}(1)} \otimes \cdots \otimes v_{\tau^{-1}(n)}$,
     conjugation acts on product operators by
     $U(\tau)(A_1 \otimes \cdots \otimes A_n)U(\tau)^* = A_{\tau^{-1}(1)} \otimes \cdots \otimes A_{\tau^{-1}(n)}$.
     When one chooses the involutive transpositions $\tau_i = (i\;n)$ ($\tau_i^{-1} = \tau_i$),
     this equals $A_{\tau_i(1)} \otimes \cdots \otimes A_{\tau_i(n)}$ (landing in
     $(B(\mathcal{H})^{\otimes n})^{(i\;n) S_{n-1} (i\;n)}$, as stated on `file.tex` line 765),
     whereas for a non-involutive coset representative $\tau_i$ with $\tau_i(n) = i$ (such as the
     $3$-cycle $(1\;2\;3)$ for $i = 1, n = 3$), permuting indices by $\tau_i$ instead of
     $\tau_i^{-1}$ gives a different operator.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2302_05354.erratum_sec35_yen_sum_over_stabilizer_ne`
    (`Papers/arxiv-2302.05354/Errata.lean`) proves for $n = 3$, $\mathcal{H} = \mathbb{C}^2$, and
    $A = \mathbb{I}^{\otimes 3}$ that summing over $\sigma \in S_2$ with frame projection
    $P_{\sigma(0)}$ does not equal $\yen_2(A)$.
  - `Papers.arxiv_2302.05354.erratum_sec35_yen_noninvolutive_coset_rep_ne`
    (`Papers/arxiv-2302.05354/Errata.lean`) proves for $n = 3$, $\mathcal{H} = \mathbb{C}^2$,
    $A = P_0 \otimes P_0 \otimes P_1 \in B(\mathcal{H}^{\otimes 3})^{S_2}$, $i = 0$, and the
    $3$-cycle coset representative $\tau$ sending $2 \mapsto 0$ that
    $(\Gamma_{P_0} \circ \yen_2)(A) \ne A_{\tau(0)} \otimes A_{\tau(1)} \otimes A_{\tau(2)}$.
- **Amended statements in Lean**:
  `Papers.arxiv_2302_05354.yenOp_perm_last_opProd_of_section`,
  `Papers.arxiv_2302.05354.yenOp_perm_last_opProd`,
  `Papers.arxiv_2302.05354.restrictionMap_canonicalProj_yenOp_perm_last_opProd_of_smul`, and
  `Papers.arxiv_2302.05354.restrictionMap_canonicalProj_yenOp_perm_last_opProd`
  (`Papers/arxiv-2302.05354/Permutations.lean`) prove both the general coset-representative
  formulas (indexing slots by $\tau_i^{-1}$) and the explicit transposition formulas with
  $\tau_i = \mathrm{swap}\;i\;(\mathrm{Fin.last}\;m)$:
  $$\yen_n(A_1 \otimes \cdots \otimes A_n) = \sum_{i=1}^n A_{(i\;n)(1)} \otimes \cdots \otimes A_{(i\;n)(n)} \otimes P_i,$$
  $$(\Gamma_{P_i} \circ \yen_n)(A_1 \otimes \cdots \otimes A_n) = A_{(i\;n)(1)} \otimes \cdots \otimes A_{(i\;n)(n)}.$$

## Source & Attribution

- **Title**: *Quantum Reference Frames on Finite Homogeneous Spaces*
- **Author(s)**: Jan Głowacki, Leon Loveridge, James Waldron
- **Copyright**: Copyright © 2023 Jan Głowacki, Leon Loveridge, James Waldron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05354 (`arXiv:2302.05354v1`); arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2302_05354` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems,
and zero `sorry`s. All six numbered propositions, all six numbered remarks, and the symmetric-group
example on $n$-fold Hilbert tensor powers $\mathcal{H}^{\otimes n}$ (for arbitrary complex Hilbert
spaces $\mathcal{H}$, and the algebraic tensor-splitting isomorphism for finite-dimensional
$\mathcal{H}$) are formalized. In Section 3.1 Remark 3 (`CovariantRelativisation.lean`), the
crossed-product covariance relation of $\yen_1$ with the right regular representation on $X = G$,
the untwisting $C^*$-algebra isomorphism
$(B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^G \simeq_{\star}
(B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^{1 \otimes G}$, and the unital `⋆`-algebra
tensor-product factorisation
$(B(\mathcal{H}_{\mathcal{S}}) \otimes B(L^2(G)))^G \simeq_{\star}
B(\mathcal{H}_{\mathcal{S}}) \otimes_{\mathbb{C}} B(L^2(G))^G$ sending $\yen_1(A)$ to
$A \otimes \mathbb{I}$ are formalized for arbitrary complex Hilbert spaces $\mathcal{H}_{\mathcal{S}}$;
passing citations to general crossed-product and Hecke crossed-product literature are noted for
context as in the source text. Two minor typographical/indexing discrepancies in Sections 3.4 and
3.5 of `arXiv:2302.05354v1` are documented with counterexamples and amended statements in
`## Formalization Notes` and `Papers/arxiv-2302.05354/Errata.lean`.

## Section-to-Module Mapping

| Paper section (`arXiv:2302.05354v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| §2.1 *Setup* (`file.tex:343–361`) | `Papers/arxiv-2302.05354/Setup.lean` | Stabiliser conjugation `stabilizer_smul_eq`, equivariant bijection `cosetEquiv` ($G/G_x \simeq X$), dimension formula `card_mul_stabilizer` and `finrank_l2Space`, unitary shift representation `frameRep` on `l2Space X = EuclideanSpace ℂ X`, canonical rank-one projections `canonicalProj` and `TauCeti.ProjValMeasure` `canonicalPVM`, covariance `covariant_canonicalProj`, conjugation action `conjAction`, diagonal representation `diagTensorRep` on `HilbertTensor ℂ H_S (l2Space X)`, and invariant $C^*$-subalgebras `invariantSubalgebra`. |
| §2.2 *States and Probabilities* (`file.tex:363–416`) | `Papers/arxiv-2302.05354/States.lean` | $G$-fixed subspace $\mathbb{C}\mathbf{1}$ (`mem_fixedSubspace_iff`, `finrank_fixedSubspace_frameRep`), Frobenius reciprocity `frobenius_character_equiv` for $\mathrm{Hom}_G(\mathbb{C}_\chi, L^2(X))$, character criterion `invariant_pureProj_iff_character` classifying $G$-invariant pure states via 1D characters trivial on $G_x$, Born-rule probability distributions `bornProb` and Riesz state bijection `densityOpEquivStateSpace`, PVM localisability `IsPVM.exists_pureState_bornProb_eq_one`, **Proposition 1 (`prop:no1`, `normOneProperty_tfae`)**, and uniform Born distribution on invariant states (`bornProb_canonicalProj_of_invariant`, `bornProb_canonicalProj_pureProj_eq_maxMixedState`). |
| §3.5 prerequisite ($\mathcal{H}^{\otimes n}$) | `Papers/arxiv-2302.05354/TensorPower.lean` | Completed $n$-fold Hilbert tensor power `HilbertTensorPower H n` for an arbitrary complex Hilbert space $H$, unitary permutation representation `HilbertTensorPower.permRep`, product bounded operators `HilbertTensorPower.opProd`, conjugation law `conj_permRep_opProd`, and isometric splitting `HilbertTensorPower.initLastEquiv` ($\mathcal{H}^{\otimes (m+1)} \simeq \mathcal{H}^{\otimes m} \otimes \mathcal{H}$). |
| §3.1 *The $\yen$ map on a homogeneous space* (`file.tex:424–466`) | `Papers/arxiv-2302.05354/Relativisation.lean` | Coset-sum relativisation map `yenOp` / `yen` and **Proposition 2 (`prop:props`)**: well-definedness, $G$-invariance, unital `⋆`-algebra homomorphism structure (`yen`), injectivity (`yen_injective`), and $C^*$-isometry (`yen_isometry`, `yen_le_iff`). |
| §3.1 Remarks 2 & 3 (`file.tex:468–481`) | `Papers/arxiv-2302.05354/CovariantRelativisation.lean` | Covariant-POVM relativisation `yenPOVM` and `CompletelyPositiveMap` packaging `yenPOVMCP`, counterexample `exists_covariantPOVM_not_injective_not_map_mul` to injectivity and multiplicativity for unsharp covariant POVMs, right regular representation `rightRegularRep` (`rightRegularRep_mem_invariantSubalgebra`) and covariance `yen_one_covariant_rightRegular`, untwisting $C^*$-isomorphism `invariantTensorSelfEquiv` (`invariantTensorSelfEquiv_yen_one`), and tensor-product factorisation `invariantTensorFactorEquiv` (`invariantRightFactorStarAlgEquiv`, `invariantTensorFactorEquiv_yen_one`) sending $\yen_1(A)$ to $A \otimes \mathbb{I}$. |
| §3.2 *Restriction map* (`file.tex:487–563`) | `Papers/arxiv-2302.05354/Restriction.lean` | Frame-conditioned restriction map `restrictionMap` and `restrictionMapState`, trace-duality characterisation `trace_comp_restrictionMap` and `eq_restrictionMap_iff_trace`, complete positivity `restrictionMapCP`, POVM preservation `isPOVM_comp_restrictionMap` and PVM non-preservation witness `exists_isPVM_not_isPVM_comp_restrictionMap`, and **Proposition 3 (`prop:2.2`)** (`restrictionMap_canonicalProj_yenOp`, `restrictionMap_canonicalProj_comp_yen`, `conjStabilizerEquiv`, `restrictionMap_canonicalProj_smul_yenOp`, `restrictionMap_canonicalProj_smul_comp_yen`, `restrictionMap_canonicalProj_yenOp_diag_comm`, `restrictionMap_canonicalProj_yen_diag_comm`, `groupTwirl_surjective`, `restrictionMap_yenOp_of_invariant`, `restrictionMap_maxMixedState_yenOp`, `restrictionMap_pureProj_constVec_yenOp`). |
| §§3.3–3.4 *Further analysis* & *Coherent states* (`file.tex:565–717`) | `Papers/arxiv-2302.05354/CoherentStates.lean` | Principal homogeneous spaces via `IsRegular` (`isRegular_iff_stabilizer_eq_bot`), pullback POVM `pullbackPOVM`, **Proposition 4 (`pullbackPOVM_tfae`)**, **Remark 4** (`finrank_l2Space_lt_card_of_stabilizer_ne_bot`, `not_isPVM_of_finrank_lt_card`, `not_isCovariantPOVM_isPVM_of_finrank_lt_card`), **Proposition 5 (`prop: yen_E_factor`, `yenPullback_eq_yen_comp_stabilizerTwirl`, `yenPullbackOp_eq_sum_orbit`)** and `restrictionMap_canonicalProj_yenPullbackOp`, coherent state vectors `coherentVec`, **Proposition 6 (`prop: povm_coherent`, `coherentStates_tfae`, `coherentStates_incomplete_tfae`)**, resolution of the identity `sum_pureProj_coherentVec`, and normalised recovery `pullbackPOVM_eq_smul_pureProj_coherentVec`. |
| §3.5 *Example: Permutations* (`file.tex:719–773`) | `Papers/arxiv-2302.05354/Permutations.lean` | Pretransitivity and non-principality for $n > 2$ (`isPretransitive_perm_fin`, `not_isRegular_perm_fin`), decomposition $L^2(\mathrm{Fin}\;n) = \mathbb{C}\mathbf{1} \oplus \mathrm{Stand}$ (`isCompl_span_constVec_standardSubrep`, `finrank_standardSubrep`), `Representation.Equiv` bridge `standardRepresentationEquiv` to `TauCeti.standardRepresentation` and irreducibility `isIrreducible_standardRepresentation`, unique invariant pure state `unique_invariant_pureProj_perm` ($n > 2$), stabiliser factor splitting `permStabilizerSplitStarAlgHom` and `permStabilizerSplitEquiv`, and product-operator formulas `yenOp_perm_last_opProd_of_section`, `yenOp_perm_last_opProd`, `restrictionMap_canonicalProj_yenOp_perm_last_opProd`, `restrictionMap_canonicalProj_yenOp_perm_eq_conj`. |
| Non-vacuity, sharpness & formalization notes | `Papers/arxiv-2302.05354/Errata.lean` | Joint non-principal intended-domain check `intendedDomain_S3_threeQubits` ($G = S_3$, $X = \mathrm{Fin}\;3$, $\mathcal{H}_{\mathcal{S}} = (\mathbb{C}^2)^{\otimes 3}$), $n = 2$ sharpness witness `exists_other_invariant_pureProj_perm_two`, and formalization notes counterexamples `erratum_sec34_pullbackPOVM_ne_pureProj_coherentVec`, `erratum_sec35_yen_sum_over_stabilizer_ne`, and `erratum_sec35_yen_noninvolutive_coset_rep_ne`. |
