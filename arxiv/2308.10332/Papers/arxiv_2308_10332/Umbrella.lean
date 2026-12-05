module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert S. Maier, "Boson Operator Ordering
   Identities from Generalized Stirling and Eulerian Numbers", arXiv:2308.10332,
   https://arxiv.org/abs/2308.10332, DOI: https://doi.org/10.1016/j.aam.2024.102678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10332.Algebra
public import Papers.arxiv_2308_10332.EulerianClosedForms
public import Papers.arxiv_2308_10332.EulerianOrdering
public import Papers.arxiv_2308_10332.Fundamentals
public import Papers.arxiv_2308_10332.StirlingClosedForms
public import Papers.arxiv_2308_10332.StirlingOrdering

/-!
# Boson Operator Ordering Identities from Generalized Stirling and Eulerian Numbers

Lean 4 formalization of Robert S. Maier, *Boson Operator Ordering Identities from Generalized
Stirling and Eulerian Numbers* (`arXiv:2308.10332`, *Adv. in Appl. Math.* 156 (2024), Paper No.
102678), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.arxiv_2308_10332.Algebra` (Sections 2–3): strided factorial powers, the
  Weyl–Heisenberg algebra $W_{\mathbb{C}}$, the extended algebra $\tilde W_{\mathbb{C}}$,
  the deformed algebra $W_{\mathbb{C}}(s)$, excess gradings, balanced subalgebras, the
  Tait–Toscano–Viskov and symmetrized identities, generalized Boole identities, and the formal
  adjoint anti-automorphism.
* `Papers.arxiv_2308_10332.Fundamentals` (Section 4): polynomial-basis, infinite-matrix
  $\mathrm{LU}$/$\mathrm{LDU}$, finite-difference, binomial-transform duality, generating-function,
  $\mathrm{PDE}$, $\mathrm{GKP}$ recurrence, reflection, and Gregory–Newton theory of the
  three-parameter triangles $S_{n,k}(\alpha, \beta; r)$, $\hat S_{n,k}(\alpha, \beta; r)$, and
  $E_{n,k}(\alpha, \beta; r)$.
* `Papers.arxiv_2308_10332.StirlingClosedForms` (Section 5): classical and $r$-shifted Stirling,
  Lah, and Bessel families, hypergeometric closed forms via ${}_2\hat F_1$, proof of the Section 5
  integer-$r$ binomial-sum conjecture for $\hat S_{n,k}(-1, 2; r)$, and probabilists' Hermite
  polynomial connection identities.
* `Papers.arxiv_2308_10332.StirlingOrdering` (Section 6 and Section 1): normal-ordering and
  four-family parametric word-to-word Stirling boson ordering identities in
  $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ and $W_{\mathbb{C}}$, split-excess cases, and explicit
  closed-form boson expansions.
* `Papers.arxiv_2308_10332.EulerianClosedForms` (Section 7): closed-form generalized Eulerian
  evaluations, row-polynomial series identities, classical and type-$B$ bridges, and prefixed-word
  descent interpretations.
* `Papers.arxiv_2308_10332.EulerianOrdering` (Section 8 and Section 1): four-family parametric
  word-to-word Eulerian boson ordering identities in $\tilde W_{\mathbb{C}}^{\mathrm{bal}}$ and
  $W_{\mathbb{C}}$, adjoint and reflection equivalences, and closed-form specializations.

## Formalization Notes

Two compiled statement discrepancies in `arXiv:2308.10332v1` are formalized with compiling
counterexamples and repaired theorems:

* In `main.tex`, lines 1141–1147 (`eq:LDU`), the $(k, k)$ diagonal entry of $\mathcal{D}(\beta)$
  is stated as $\beta^k / k!$ instead of $\beta^k k!$
  (`vandermonde_ldu_div_factorial_counterexample` and `vandermonde_ldu`).
* In `main.tex`, lines 1840–1842, the finite-difference formula for $S_{n,k}(-e, -e'; R - R')$
  omits the factor $(-e')^{-k}$ (`generalizedStirling_neg_neg_unscaled_sum_counterexample` and
  `generalizedStirling_neg_neg_eq_sum`).

See `README.md#formalization-notes` for details.
-/

public section

namespace Papers.arxiv_2308_10332

end Papers.arxiv_2308_10332
