# Banach's Theorem in Higher Order Reverse Mathematics (`arXiv:2303.05355v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order reverse mathematics*, `arXiv:2303.05355v2` (*Computability* 12 (2023) 203–225, DOI `10.3233/COM-230453`).

## Formalization Notes

- **Paper**: Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order reverse mathematics*, `arXiv:2303.05355v2` (*Computability* 12 (2023) 203–225, DOI `10.3233/COM-230453`).

The notes below record one repairable omitted-hypothesis discrepancy identified during the Lean 4 formalization of `main.tex` (`arXiv:2303.05355v2`). Both a genuine-model counterexample to the literal unguarded statement and the sharp continuity-guarded theorem matching the authors' proof are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 7.3 (`main.tex:1562–1566`, `arXiv:2303.05355v2`): Omitted Continuity Hypothesis on Injections

#### Statement in `arXiv:2303.05355v2`

In Section 7 (`main.tex:1562–1566`), Theorem 7.3 states over $\mathsf{RCA}_0^\omega$:

> The principle $(\exists^2)$ is equivalent to the statement that for every compact complete separable metric space $X$, there is a function $B'_X$ that maps each pair of injections from $X$ to $X$ to a bijection satisfying Banach's theorem.

#### Mathematical Issue

In the proof of the forward direction $(\exists^2) \implies (\forall X\text{ compact},\, \exists B'_X)$ (`main.tex:1569–1572`), the authors apply Lemma 7.2 ($(\exists^2) \to (\mathsf{M})$) to compute moduli of uniform continuity $M(f)$ and $M(g)$, and then invoke Theorem 6.8(2) on the joint modulus $\max(M(f), M(g))$:

> Assuming $(\exists^2)$, by Lemma 7.2 we may use the function $M$ to calculate moduli of uniform continuity for $f$ and $g$. The pointwise maximum function $\max(M(f), M(g))$ is a joint modulus of uniform continuity for $f$ and $g$.

By Definition 7.1 (`main.tex:1475–1479`), the functional $M$ produces a modulus of uniform continuity only when $f$ and $g$ are *continuous* functions $X \to X$. In Theorem 6.8 (`main.tex:1293–1299` and `1411–1419`), continuity was automatic because $B_X(f, g, m)$ was guarded by the hypothesis that $m$ is a joint modulus of uniform continuity for $f$ and $g$. When Theorem 7.3 removes the modulus parameter $m$, omitting the hypothesis that $f$ and $g$ are continuous expands the domain of $B'_X$ to arbitrary (possibly discontinuous) injections in the higher-order structure.

Over Kohlenbach's base theory $\mathsf{RCA}_0^\omega$ (`main.tex:176–182`), primitive recursion is restricted to number-valued output type $0$ (`R_0` / `natRec0`), without full type-$1$ primitive recursion $R_1$. Consequently, the arithmetical combinator model `TypeStructure.arith` (the `TermModel` generated over $\mathbb{N}$ by combinators, basic arithmetic, `natRec0`, Kleene's `exists2`, and `qfAC00`) satisfies $\mathsf{ACA}_0^\omega$ — and hence $\mathsf{RCA}_0^\omega + (\exists^2)$ — while its second-order part consists strictly of the arithmetical sets $\bigcup_k \Delta^0_{k+1}$ and omits the $\omega$-jump $\emptyset^{(\omega)}$. Using `exists2`, `TypeStructure.arith` nevertheless contains discontinuous injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ on compact Cantor space whose alternating `(f, g)`-ancestry chains verify finite-depth Turing-jump tables up to arbitrary depth $n$, forcing any Banach bijection $H : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ for $(f, g)$ to compute $\emptyset^{(\omega)}$, which does not exist in `TypeStructure.arith`.

#### Formalized Counterexample (Standard Lean Axioms)

In `Papers/arxiv_2303_05355/UnguardedBanachCounterexample.lean` (built on `PaperLib/Logic/ReverseMathematics/ArithTypeModel.lean`), the literal unguarded predicate `IsUnguardedBanachCompactFunctional` / `ModelsUnguardedBanachCompact` is refuted on compact Cantor space $2^{\mathbb{N}}$ inside `TypeStructure.arith`:

- `Papers.arxiv_2303_05355.exists_arith_cantor_inj_without_banachBij`: exhibits two injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ in `TypeStructure.arith` admitting no Banach bijection in `TypeStructure.arith`.
- `Papers.arxiv_2303_05355.not_modelsUnguardedBanachCompact_arith_cantor`: proves `¬ ModelsUnguardedBanachCompact (cantorCSMS arith_isRCA0Omega)`.
- `Papers.arxiv_2303_05355.not_unguarded_thm73`: proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) both the joint satisfiability witness `arith.IsRCA0Omega ∧ arith.ModelsExists2 ∧ (cantorCSMS arith_isRCA0Omega).IsCompact` and the negation of the literal unguarded equivalence of Theorem 7.3.

#### Sharp Continuity-Guarded Repair and Downstream Impact

Restoring the continuity condition used in `main.tex:1569–1572` — requiring $B'_X(f, g)$ to produce a Banach bijection whenever $f, g : X \to X$ are *continuous* injections (`IsContBanachCompactFunctional`, `ModelsContBanachCompact`) — yields a true equivalence over $\mathsf{RCA}_0^\omega$, proved under standard Lean axioms in `Papers/arxiv_2303_05355/UniformContinuityModuli.lean`:

- `Papers.arxiv_2303_05355.modelsExists2_iff_forall_compact_contBanachCompact`: proves `M.ModelsExists2 ↔ ∀ X : CodedCSMS M, X.IsCompact → ModelsContBanachCompact X` for every `M` satisfying `M.IsRCA0Omega`.
- `Papers.arxiv_2303_05355.modelsExists2_tfae_contBanachCompact`: proves the four-way equivalence between `M.ModelsExists2`, `∀ X : CodedCSMS M, X.IsCompact → ModelsContBanachCompact X`, `ModelsContBanachCompact (unitIntervalCSMS hRCA)`, and `ModelsContBanachCompact (cantorCSMS hRCA)`.

No downstream lemma, proposition, or corollary in `main.tex` cites Theorem 7.3; the remaining results of Section 7 (Lemma 7.4 and Proposition 7.5) depend only on Definition 7.1 and $(\mathsf{MUC}) \to (\mathsf{M})$ and are formalized as stated.

## Source & Attribution

- **Title**: *Banach's theorem in higher order reverse mathematics*
- **Author(s)**: Jeffry L. Hirst, Carl Mummert
- **Copyright**: Copyright © 2023 Jeffry L. Hirst, Carl Mummert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05355 (`arXiv:2303.05355v2`); DOI: https://doi.org/10.3233/COM-230453; Computability 12 (2023) 203-225
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Context

One omitted-hypothesis discrepancy in `arXiv:2303.05355v2` is documented in `## Formalization Notes`:

- **Theorem 7.3 (`main.tex:1562–1566`)**: The literal text omits the requirement that the injections $f, g : X \to X$ on a compact complete separable metric space $X$ be *continuous*, although its proof (`main.tex:1569–1572`) applies Lemma 7.2 to compute uniform continuity moduli $M(f)$ and $M(g)$. Over Kohlenbach's $\mathsf{RCA}_0^\omega$ (where primitive recursion has base output type $0$), the arithmetical combinator model `TypeStructure.arith` models $\mathsf{RCA}_0^\omega + (\exists^2)$ while omitting $\emptyset^{(\omega)}$ from its second-order part and admitting discontinuous injections $f, g : 2^{\mathbb{N}} \to 2^{\mathbb{N}}$ with no Banach bijection in `TypeStructure.arith`.
  - **Standard-Lean-axioms disproof of unguarded statement**: `Papers.arxiv_2303_05355.exists_arith_cantor_inj_without_banachBij`, `Papers.arxiv_2303_05355.not_modelsUnguardedBanachCompact_arith_cantor`, and `Papers.arxiv_2303_05355.not_unguarded_thm73` (`UnguardedBanachCounterexample.lean`).
  - **Sharp continuity-guarded repair**: `Papers.arxiv_2303_05355.modelsExists2_iff_forall_compact_contBanachCompact` and `Papers.arxiv_2303_05355.modelsExists2_tfae_contBanachCompact` (`UniformContinuityModuli.lean`).

---

## Module Layout

### Paper Modules (`Papers/arxiv_2303_05355/`)

| Module | Section(s) in `main.tex` | Summary |
|:--- |:--- |:--- |
| `Introduction.lean` | §1 (`L93–232`) | Classical Banach partition (`banach_partition`, `banach_bijection`, Theorem 1.1 and Corollary 1.2), second-order countable/bounded Banach principles, and $(\exists^2) \leftrightarrow (\mu_0) \leftrightarrow (\mu)$ (Proposition 1.5). |
| `BoundedBanach.lean` | §1 (`L138–145`) | Forward proof $\mathsf{WKL}_0 \to \text{(Bounded Countable Banach)}$ (Theorem 1.4) via infinite prefix trees of partial Banach partitions. |
| `BoundedBanachReversal.lean` | §1 (`L138–145`) | $\Sigma^0_1$-separation injections `b10F0`/`b10F1` and the even-parity case of the reversal $\text{(Bounded Countable Banach)} \to \mathsf{WKL}_0$. |
| `CountableBanach.lean` | §1 (`L130–145`) | Odd-parity completion of $\mathsf{WKL}_0 \leftrightarrow \text{(Bounded Countable Banach)}$ (Theorem 1.4) and full proof of $\mathsf{ACA}_0 \leftrightarrow \text{(Countable Banach)}$ (Theorem 1.3). |
| `Countability.lean` | §2 (`L236–325`) | Uncountability of $2^{\mathbb{N}}$ in $\mathsf{RCA}_0^2$ (`¬ C_enum`, Proposition 2.1), no-characteristic-range theorem (Proposition 2.2), unprovability of $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$ (Corollary 2.3), disproof under $\Sigma^1_1\text{-}\mathsf{CA}$ with type-2 parameters (Corollary 2.4), and $\mathsf{C}_{\mathrm{inj}} \to (\exists^2)$ (Proposition 2.5). |
| `RangeBounding.lean` | §3 (`L330–465`) | Pointwise and sequence equivalences between range indicators $\rho(f, g)$ and range bounds $\beta(f, h)$ (Propositions 3.1 and 3.2), uniform translator $T_{\beta \to \rho}$ (Proposition 3.3), and $(\exists^2) \leftrightarrow \exists T_{\rho \to \beta}$ (Proposition 3.4). |
| `OmniscienceRealizers.lean` | §4 (`L478–702`) | Formal Weihrauch and strong Weihrauch reducibility in $\mathsf{RCA}_0^\omega$ (Proposition 4.4), $\mathsf{LLPO} \equiv_{\mathrm{sW}} \mathsf{LLPO}_{\min}$ (Proposition 4.1), $\mathsf{LLPO} \le_{\mathrm{sW}} \mathsf{LPO}$ (Proposition 4.5), and $(\exists^2) \leftrightarrow (\mathsf{LLPO}) \leftrightarrow (\mathsf{LLPO}_{\min}) \leftrightarrow (\mathsf{WKL})$ (Proposition 4.2, Theorem 4.3, Proposition 4.6). |
| `BanachNat.lean` | §5 (`L705–1003`) | Bounded Banach functional $\mathsf{bB}_{\mathbb{N}}$ (Definition 5.1, Proposition 5.2), bounding functional $\mathsf{b}$ (Definition 5.3, Lemma 5.4), Banach functional $\mathsf{B}_{\mathbb{N}}$ (Definition 5.5, Proposition 5.6), hard reversal $(\mathsf{bB}_{\mathbb{N}}) \to (\mathsf{LLPO})$ (Proposition 5.7), and the equivalence $(\exists^2) \leftrightarrow (\mathsf{B}_{\mathbb{N}}) \leftrightarrow (\mathsf{bB}_{\mathbb{N}})$ (Theorem 5.8). |
| `CompactRange.lean` | §6 (`L1006–1131`) | Kohlenbach's discontinuity equivalence (Proposition 6.1) and closed-image range-characterization functionals on compact coded complete separable metric spaces (Lemmas 6.2 and 6.3). |
| `CompactInverse.lean` | §6 (`L1136–1281`) | Preimage-selector / continuous-inverse functionals on compact coded complete separable metric spaces and reversal on $2^{\mathbb{N}}$ (Lemmas 6.4 and 6.5). |
| `CompactBanach.lean` | §6 (`L1293–1406`) | Definition 6.6 of $(\mathsf{B}_X)$ and Lemma 6.7: $(\exists^2) \to (\mathsf{B}_X)$ on every compact coded complete separable metric space via uniform separation of $X_f$ and $X_g$. |
| `CompactBanachReversal.lean` | §6 (`L1411–1466`) | Reversals $(\mathsf{B}_{[0,1]}) \to (\exists^2)$ and $(\mathsf{B}_{2^{\mathbb{N}}}) \to (\exists^2)$, completing Theorem 6.8. |
| `UniformContinuityModuli.lean` | §7 (`L1471–1578`) | Modulus principle $(\mathsf{M})$ (Definition 7.1), $(\mathsf{MUC}) \to (\mathsf{M})$ and non-reversal $(\mathsf{M}) \not\to (\exists^2)$, Lemma 7.2 ($(\exists^2) \to (\mathsf{M})$), and continuity-guarded Theorem 7.3. |
| `UnguardedBanachCounterexample.lean` | §7 (`L1562–1566`) | Counterexample to the literal unguarded statement of Theorem 7.3 on $2^{\mathbb{N}}$ in `TypeStructure.arith` (`not_unguarded_thm73`). |
| `SimpsonContinuousCode.lean` | §7 (`L1583–1628`) | Simpson quintuple codes `IsSimpsonContCode` and Lemma 7.4 (`exists_contFun_of_isSimpsonContCode`). |
| `ModulusSecondOrderTheory.lean` | §7 (`L1615–1629`) | Reversal $(\mathsf{M}) \to \mathsf{WKL}_0$ (`modelsWKL0_of_modelsModulusM`) and Proposition 7.5 (`secondOrder_holds_rca0Omega_modulusM_iff_wkl0`). |

### Supporting `PaperLib` Foundations (`PaperLib/Logic/ReverseMathematics/`)

- `SimpleTypeModel.lean`, `TypeCombinators.lean`, `ContinuityModel.lean`, `ArithTypeModel.lean`, `ContinuousAssociate*.lean`, `Kleene*.lean`: extensional finite-type structures (`TypeStructure`), $\mathsf{RCA}_0^\omega$, $\mathsf{ACA}_0^\omega$, $\mathsf{Z}_2^\omega$, Kleene's $(\exists^2)$, $(\mu)$, $(\mu_0)$, $(\mathsf{MUC})$, $\mathsf{QF\text{-}AC}$, continuous/arithmetical/ECF/Kleene-HEO type models.
- `Sigma1Separation.lean`, `HigherOrderConservativity.lean`: second-order $\Sigma^0_1$ separation equivalences with $\mathsf{WKL}_0$ and unconditional higher-order conservativity/consistency proofs.
- `CodedMetricSpace.lean`, `CodedContinuousFunction.lean`, `CodedCompactness.lean`, `CanonicalCodedSpaces.lean`: Kohlenbach's higher-order representation of complete separable metric spaces (`CodedCSMS`), continuous and sequentially continuous maps, moduli of uniform continuity, $(\mathsf{M})$, total boundedness, and canonical spaces $\mathbb{R}$, $[0, 1]$, and $2^{\mathbb{N}}$.

---

## Theorem-by-Theorem Correspondence (`main.tex`)

All declarations below are in `namespace Papers.arxiv_2303_05355` unless explicitly prefixed with `TypeStructure.`.

| # | `main.tex` Item | Lines | Module | Lean Declaration(s) |
|:--- |:--- |:--- |:--- |:--- |
| 1 | Theorem 1.1 (Banach) | `109–115` | `Introduction.lean` | `banach_partition_of_mapsTo`, `banach_partition` |
| 2 | Corollary 1.2 (Banach's Theorem) | `120–125` | `Introduction.lean` | `banach_bijection_on`, `banach_bijection` |
| 3 | Theorem 1.3 (Hirst Theorem 4.1) | `130–136` | `CountableBanach.lean` | `modelsACA0_iff_modelsCountableBanach`, `modelsCountableBanach_of_modelsACA0`, `modelsACA0_of_modelsCountableBanach` |
| 4 | Theorem 1.4 (Hirst Theorem 4.2) | `138–145` | `BoundedBanach.lean`, `BoundedBanachReversal.lean`, `CountableBanach.lean` | `modelsWKL0_iff_modelsBoundedCountableBanach`, `modelsBoundedCountableBanach_of_modelsWKL0`, `modelsWKL0_of_modelsBoundedCountableBanach` |
| 5 | Proposition 1.5 (Equivalence of $(\exists^2)$, $(\mu_0)$, $(\mu)$) | `211–219` | `Introduction.lean` | `modelsExists2_tfae_modelsMu`, `modelsExists2_iff_modelsMu0`, `modelsMu0_iff_modelsMu`, `modelsExists2_iff_modelsMu` |
| 6 | Proposition 2.1 ($\mathsf{RCA}_0^2 \vdash \neg \mathsf{C}_{\mathrm{enum}}$) | `257–258` | `Countability.lean` | `not_codedBinEnum_of_modelsRCA0`, `not_modelsCEnum_of_rca02`, `not_modelsCEnum_of_isRCA0Omega` |
| 7 | Proposition 2.2 (No range characteristic function for $2^{\mathbb{N}} \hookrightarrow \mathbb{N}$; $\neg \mathsf{C}_{\mathrm{bij}}$) | `275–278` | `Countability.lean` | `not_exists_binRangePosChar_of_inj`, `not_exists_binRangeChar_of_inj`, `not_modelsCBij_of_qfac01` |
| 8 | Corollary 2.3 ($\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$ unprovable in $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$) | `297–298` | `Countability.lean` | `exists_z2Omega_qfac01_cInj_not_cBij`, `not_provable_cInj_imp_cBij_z2Omega_qfac01` *(uses `normannSanders_z2Omega_models_qfac01_cInj`)* |
| 9 | Corollary 2.4 ($\mathsf{C}_{\mathrm{inj}}$ disprovable with $\Sigma^1_1\text{-}\mathsf{CA}$ + type-2 parameters) | `308–311` | `Countability.lean` | `not_modelsCInj_of_qfac01_sigma11CA2` |
| 10 | Proposition 2.5 ($\mathsf{C}_{\mathrm{inj}} \to (\exists^2)$) | `320–322` | `Countability.lean` | `modelsExists2_of_modelsCInj` |
| 11 | Proposition 3.1 (Pointwise translation $\rho(f, g) \leftrightarrow \beta(f, h)$) | `347–349` | `RangeBounding.lean` | `exists_isRangeChar_iff_exists_isRangeBound`, `exists_isRangeBound_of_isRangeChar`, `exists_isRangeChar_of_isRangeBound` |
| 12 | Proposition 3.2 (Sequence translation $\langle g_i \rangle \leftrightarrow \langle h_i \rangle$) | `372–380` | `RangeBounding.lean` | `exists_seq_isRangeChar_iff_exists_seq_isRangeBound`, `exists_seq_isRangeBound_of_isRangeChar`, `exists_seq_isRangeChar_of_isRangeBound` |
| 13 | Proposition 3.3 ($T_{\beta \to \rho}$ in $\mathsf{RCA}_0^\omega$) | `411–415` | `RangeBounding.lean` | `boundToCharTranslator`, `isRangeChar1_boundToCharTranslator`, `exists_boundToCharTranslator` |
| 14 | Proposition 3.4 ($(\exists^2) \leftrightarrow \exists T_{\rho \to \beta}$) | `434–443` | `RangeBounding.lean` | `modelsExists2_iff_exists_charToBoundTranslator`, `exists_charToBoundTranslator_of_modelsExists2`, `modelsExists2_of_exists_charToBoundTranslator` |
| 15 | Proposition 4.1 ($\mathsf{LLPO} \equiv_{\mathrm{sW}} \mathsf{LLPO}_{\min}$ and $(\mathsf{LLPO}) \leftrightarrow (\mathsf{LLPO}_{\min})$) | `516–519` | `OmniscienceRealizers.lean` | `llpo_strongWeihrauchEquiv_llpoMin`, `llpo_strongWeihrauchLe_llpoMin`, `llpoMin_strongWeihrauchLe_llpo` |
| 16 | Proposition 4.2 ($(\mathsf{LLPO}) \to (\exists^2)$) | `570–572` | `OmniscienceRealizers.lean` | `modelsExists2_of_modelsLLPO` |
| 17 | Theorem 4.3 ($(\exists^2) \leftrightarrow (\mathsf{LLPO})$) | `610–615` | `OmniscienceRealizers.lean` | `modelsExists2_iff_modelsLLPO`, `modelsLLPO_iff_modelsLLPOmin` |
| 18 | Proposition 4.4 ($\mathsf{P} \le_{\mathrm{W}} \mathsf{Q} \to ((\mathsf{Q}) \to (\mathsf{P}))$) | `634–637` | `OmniscienceRealizers.lean` | `formalWeihrauchLe_imp_models`, `formalStrongWeihrauchLe_imp_models` |
| 19 | Proposition 4.5 ($\mathsf{LLPO} \le_{\mathrm{sW}} \mathsf{LPO}$) | `652–654` | `OmniscienceRealizers.lean` | `llpo_strongWeihrauchLe_lpo`, `llpoMin_strongWeihrauchLe_lpo` |
| 20 | Proposition 4.6 ($(\exists^2) \leftrightarrow (\mathsf{WKL})$) | `679–687` | `OmniscienceRealizers.lean` | `modelsExists2_iff_modelsWKL`, `modelsWKL_of_modelsExists2`, `modelsExists2_of_modelsWKL` |
| 21 | Definition 5.1 (Bounded Banach functional $\mathsf{bB}_{\mathbb{N}}$) | `711–714` | `BanachNat.lean` | `IsBoundedBanachNatFunctional`, `ModelsBoundedBanachNat` |
| 22 | Proposition 5.2 ($(\mathsf{WKL}) \to (\mathsf{bB}_{\mathbb{N}})$) | `716–718` | `BanachNat.lean` | `modelsBoundedBanachNat_of_modelsWKL` |
| 23 | Definition 5.3 (Bounding functional $\mathsf{b}$) | `768–771` | `BanachNat.lean` | `IsBoundingFunctional`, `ModelsBoundingFunctional` |
| 24 | Lemma 5.4 ($(\exists^2) \to (\mathsf{b})$) | `773–775` | `BanachNat.lean` | `modelsBoundingFunctional_of_modelsExists2` |
| 25 | Definition 5.5 (Banach functional $\mathsf{B}_{\mathbb{N}}$) | `784–789` | `BanachNat.lean` | `IsBanachNatFunctional`, `ModelsBanachNat` |
| 26 | Proposition 5.6 ($(\exists^2) \to (\mathsf{B}_{\mathbb{N}})$) | `791–793` | `BanachNat.lean` | `modelsBanachNat_of_modelsExists2` |
| 27 | Proposition 5.7 ($(\mathsf{bB}_{\mathbb{N}}) \to (\mathsf{LLPO})$) | `802–804` | `BanachNat.lean` | `modelsLLPO_of_modelsBoundedBanachNat` |
| 28 | Theorem 5.8 ($(\exists^2) \leftrightarrow (\mathsf{B}_{\mathbb{N}}) \leftrightarrow (\mathsf{bB}_{\mathbb{N}})$) | `992–999` | `BanachNat.lean` | `modelsExists2_tfae_banachNat`, `modelsExists2_iff_modelsBanachNat`, `modelsExists2_iff_modelsBoundedBanachNat` |
| 29 | Proposition 6.1 (Kohlenbach Proposition 3.7) | `1042–1049` | `CompactRange.lean` | `modelsExists2_tfae_discontinuous` |
| 30 | Lemma 6.2 (Range characteristic functional on compact spaces) | `1056–1061` | `CompactRange.lean` | `IsRangeCharFunctional`, `rangeCharOp`, `exists_total_rangeCharFunctional_of_modelsExists2`, `exists_rangeCharFunctional_of_modelsExists2` |
| 31 | Lemma 6.3 (Equivalence of $(\exists^2)$ with range characteristic functionals) | `1103–1113` | `CompactRange.lean` | `modelsExists2_tfae_rangeCharFunctional`, `modelsExists2_of_cantor_rangeCharFunctional` |
| 32 | Lemma 6.4 (Preimage-selector functional on compact spaces) | `1136–1142` | `CompactInverse.lean` | `IsPreimageSelector`, `exists_map_preimageSelector_of_modelsExists2`, `exists_preimageSelector_of_modelsExists2` |
| 33 | Lemma 6.5 (Equivalence of $(\exists^2)$ with preimage-selector functionals) | `1218–1228` | `CompactInverse.lean` | `modelsExists2_tfae_preimageSelector`, `modelsExists2_of_cantor_preimageSelector` |
| 34 | Definition 6.6 (Compact Banach functional $B_X$, $(\mathsf{B}_X)$) | `1293–1299` | `CompactBanach.lean` | `IsBanachCompactFunctional`, `ModelsBanachCompact` |
| 35 | Lemma 6.7 ($(\exists^2) \to (\mathsf{B}_X)$ for compact $X$) | `1304–1306` | `CompactBanach.lean` | `modelsBanachCompact_of_modelsExists2` |
| 36 | Theorem 6.8 (Equivalence of $(\exists^2)$, $(\forall X\text{ compact})(\mathsf{B}_X)$, $(\mathsf{B}_{[0,1]})$, $(\mathsf{B}_{2^{\mathbb{N}}})$) | `1411–1419` | `CompactBanachReversal.lean` | `modelsExists2_tfae_banachCompact`, `modelsExists2_of_banachCompact_unitInterval`, `modelsExists2_of_banachCompact_cantor` |
| 37 | Definition 7.1 (Modulus functional $M$, principle $(\mathsf{M})$) | `1475–1479` | `CodedCompactness.lean`, `UniformContinuityModuli.lean` | `TypeStructure.CodedCSMS.IsModulusFunctional`, `TypeStructure.ModelsModulusM`, `modelsModulusM_of_modelsMUC`, `not_modelsExists2_of_modelsModulusM` |
| 38 | Lemma 7.2 ($(\exists^2) \to (\mathsf{M})$) | `1488–1490` | `UniformContinuityModuli.lean` | `modelsModulusM_of_modelsExists2` |
| 39 | Theorem 7.3 (see `## Formalization Notes`) | `1562–1566` | `UnguardedBanachCounterexample.lean`, `UniformContinuityModuli.lean` | Disproof of literal unguarded text: `not_unguarded_thm73` (`exists_arith_cantor_inj_without_banachBij`, `not_modelsUnguardedBanachCompact_arith_cantor`); continuity-guarded repair: `modelsExists2_iff_forall_compact_contBanachCompact`, `modelsExists2_tfae_contBanachCompact` |
| 40 | Lemma 7.4 (Realizing Simpson continuous function codes) | `1583–1589` | `SimpsonContinuousCode.lean` | `IsSimpsonContCode`, `exists_contFun_of_isSimpsonContCode`, `exists_modulus_of_isSimpsonContCode_unitInterval` |
| 41 | Proposition 7.5 (Second-order part of $\mathsf{RCA}_0^\omega + (\mathsf{M})$ is $\mathsf{WKL}_0$) | `1615–1617` | `ModulusSecondOrderTheory.lean` | `modelsWKL0_of_modelsModulusM`, `secondOrder_holds_rca0Omega_modulusM_iff_wkl0` *(uses `kohlenbach_muc_conservative_over_wkl0`)* |
