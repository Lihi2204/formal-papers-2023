module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15824.CayleyTreeSOS
public import Papers.arxiv_2310_15824.CompatibilityAndGibbs
public import Papers.arxiv_2310_15824.ThreeStateReduction
public import Papers.arxiv_2310_15824.MultipleGibbsTheorem1
public import Papers.arxiv_2310_15824.BoundaryCaseLemma1
public import Papers.arxiv_2310_15824.BoundaryCaseTheorem2
public import Papers.arxiv_2310_15824.ComparisonKnownMeasures

/-!
# A New Set of Gibbs Measures for the SOS Model on a Cayley Tree

Lean 4 formalization under standard Lean axioms of Muzaffar M. Rahmatullaev and Bunyod U. Abraev,
*"A new set of Gibbs measures for the SOS model on a Cayley tree"* (`arXiv:2310.15824v1`):

- `Papers.«arxiv-2310.15824».CayleyTreeSOS`: finite-volume SOS Hamiltonian on balls $V_n$,
  Boltzmann weights, finite-volume Gibbs distributions $\mu^{(n)}$, and the tree recursion
  operator $F(h, m, \theta)$ (Section 1, Equations (1)–(2)).
- `Papers.«arxiv-2310.15824».CompatibilityAndGibbs`: Kolmogorov compatibility criteria (on $V$
  and on $V \setminus \{x^0\}$) and existence, uniqueness, and injectivity of splitting Gibbs
  measures via the Ionescu–Tulcea trajectory kernel (Section 1, Theorem 1 `\label{theor1}`).
- `Papers.«arxiv-2310.15824».ThreeStateReduction`: two-valued vertex labelings with parameters
  $(a, b, c, d)$ (`\mu_{h,l}`), reduction to the invariant subspace $I = \{(0, h_2, 0, l_2)\}$,
  and calculus of $f(x, \theta)$ (Section 2, Equations (3)–(6) and Lemma 1 `\label{L1}`).
- `Papers.«arxiv-2310.15824».MultipleGibbsTheorem1`: existence of at least three distinct
  splitting Gibbs measures when $b \ne 0$ and $\psi'(h_2^*) > 1$ (Section 2, Equation (7),
  Theorem 1 `\label{TH1}`, and Remark 1 dual $l_2$ elimination and 3-SGM lift).
- `Papers.«arxiv-2310.15824».BoundaryCaseLemma1`: critical parameters $\theta_c(d)$ and
  $c_{1,2}^*(\theta)$ and exact solution count $N(\theta, c) \in \{1, 2, 3\}$ for $b = 0$
  (Section 2, Equations (8)–(18) and Lemma 1 `\label{lem1}`).
- `Papers.«arxiv-2310.15824».BoundaryCaseTheorem2`: existence of $1$, $2$, or $3$ pairwise
  distinct splitting Gibbs measures in the boundary regime $b = 0$ (Section 2, Theorem 2
  `\label{thm2}` and Remark 2(2) `\label{rk1}`).
- `Papers.«arxiv-2310.15824».ComparisonKnownMeasures`: group $G_k$ and $G_k^{(2)}$-periodicity
  on `InvolutionCayleyTree`, comparison with translation-invariant ($a = c$), $G_k^{(2)}$-periodic
  ($a = d = 0$), and Equation (23) ($a = c + 2, d = b + 2$) Gibbs measures, plus $\Gamma^4$,
  $\Gamma^5$, and $\Gamma^{512}$ witnesses (Section 3 `\label{Res1}`, Defs. 1–2, Eqs. (20)–(23)).
-/

@[expose] public section

namespace Papers.arxiv_2310_15824

end Papers.arxiv_2310_15824
