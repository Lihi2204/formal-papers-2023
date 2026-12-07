module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drozdov, Taro Kimura, "Structure of
   deformed $w_{1+\infty}$ symmetry and topological generalization in Celestial CFT",
   arXiv:2306.11693, https://arxiv.org/abs/2306.11693, DOI:
   https://doi.org/10.1016/j.physletb.2023.138272. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11693.SuperWExtension

/-!
# Chiral Free-Ghost Wick Calculus and $\mathcal{N}=2$ Pole Matching

This module formalizes the complete free-ghost realization analysis of Section 4.1
(`(4.3)`--`(4.14d)`, `\eqref{G-OPE}`--`\eqref{B-const-d}`, `arXiv:2306.11693v2`, lines 518--658)
of Pavel Drozdov and Taro Kimura, *Structure of deformed $w_{1+\infty}$ symmetry and topological
generalization in Celestial CFT* under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_11693.ghostWickChannelITriple`,
  `Papers.arxiv_2306_11693.ghostWickChannelIDoubleCB`,
  `Papers.arxiv_2306_11693.ghostWickChannelIDoubleCDB`,
  `Papers.arxiv_2306_11693.ghostWickChannelIITriple`,
  `Papers.arxiv_2306_11693.ghostWickChannelIIDoubleCB`,
  `Papers.arxiv_2306_11693.ghostWickChannelIIDoubleCDB`: Channel I ($k = m, l = m + q_1 - 1$)
  and Channel II ($l = m, k = m + q_2 - 1$) single-contraction contributions for normal-ordered
  $(b_i, c_j)$ bilinears under $b_i(z, \bar z) c_j(w, \bar w) \sim \delta_{ij} / ((z - w)
  (\bar z - \bar w))$ (`(4.4)` = `\eqref{ghost-OPE}`) and radial-ordered
  $c_i(z, \bar z) b_j(w, \bar w) \sim -\delta_{ij} / ((z - w)(\bar z - \bar w))$.
* `Papers.arxiv_2306_11693.ghostWickTripleCoeff`,
  `Papers.arxiv_2306_11693.ghostWickDoubleCB_Coeff`,
  `Papers.arxiv_2306_11693.ghostWickDoubleCDB_Coeff`,
  `Papers.arxiv_2306_11693.ghostWickSingleD2CB_Coeff`,
  `Papers.arxiv_2306_11693.ghostWickSingleDCDB_Coeff`,
  `Papers.arxiv_2306_11693.ghostWickSingleCD2B_Coeff`,
  `Papers.arxiv_2306_11693.ghostWickTripleCoeff_eq_zero_of_symm`,
  `Papers.arxiv_2306_11693.wInftyGhostBilinear_ope_closure`,
  `Papers.arxiv_2306_11693.printedGhostBilinear_wickCoeffs_eq`,
  `Papers.arxiv_2306_11693.printedGhostBilinear_triplePole_ne_zero_counterexample`: combined
  triple-pole $(\bar z - \bar w)^{-3}$, double-pole $(\bar z - \bar w)^{-2}$, and single-pole
  $(\bar z - \bar w)^{-1}$ descendant coefficients, vanishing of the triple pole under
  $q$-independent $\beta(q, m)$ and $(q + k)$-dependent $\alpha(q, k)$, exact positive
  $w_{1+\infty}$ bilinear OPE closure for $\alpha(q, k) = q + k + c, \beta(q, k) = k + c$,
  and explicit refutation of the printed `(4.5)`--`(4.7)` weights $\alpha(q, k) = q + 2,
  \beta(q, k) = k + 1$.
* `Papers.arxiv_2306_11693.fermionicOPESingularTerm_zero_eq`,
  `Papers.arxiv_2306_11693.fermionicOPESingularTerm_one_eq`,
  `Papers.arxiv_2306_11693.fermionicOPESingular_zero_one_eq`,
  `Papers.arxiv_2306_11693.fermionicOPESingularTerm_one_match_iff`,
  `Papers.arxiv_2306_11693.fermionicOPESingularTerm_one_erratum_counterexample`,
  `Papers.arxiv_2306_11693.fermionicOPESingular_zero_one_match_iff`,
  `Papers.arxiv_2306_11693.fermionicOPESingular_zero_one_eq_realization`,
  `Papers.arxiv_2306_11693.fermionicModeAnticommutator_zero_one_eq`,
  `Papers.arxiv_2306_11693.fermionicModeAnticommutator_pos_zero_one_eq`,
  `Papers.arxiv_2306_11693.fermionicModeAnticommutator_zero_one_nonempty`: complete
  $p \in \{0, 1\}$ pole matching between `\eqref{G-OPE}` (`(4.3)`) and `\eqref{GG-real}`
  (`(4.12)`), uniquely fixing $B_{q_1, q_2}^{0, 0} = 4$, $\tilde B_{q_1, q_2}^{0, 0} = 0$,
  $B_{q_1, q_2}^{1, 0} = B_{q_1, q_2}^{1, 1} = 0$, and
  $\tilde B_{q_1, q_2}^{1, 0} = \tilde B_{q_1, q_2}^{1, 1} = -2$ for $q_1, q_2 \ne 1$,
  $\kappa \ne 0$, together with the 2D contour mode anticommutator `(4.13)` and its unconditional
  joint non-vacuity witness.

## Source correspondence

* Section 4.1 Equations `(4.4)`--`(4.10)` (`\eqref{ghost-OPE}`--`(4.10)`, `arXiv:2306.11693v2`,
  lines 543--596): `ghostWickChannelITriple`, `ghostWickChannelIDoubleCB`,
  `ghostWickChannelIDoubleCDB`, `ghostWickChannelIITriple`, `ghostWickChannelIIDoubleCB`,
  `ghostWickChannelIIDoubleCDB`, `ghostWickTripleCoeff`, `ghostWickDoubleCB_Coeff`,
  `ghostWickDoubleCDB_Coeff`, `ghostWickSingleD2CB_Coeff`, `ghostWickSingleDCDB_Coeff`,
  `ghostWickSingleCD2B_Coeff`, `ghostWickTripleCoeff_eq_channel_sum`,
  `ghostWickDoubleCB_Coeff_eq_channel_sum`, `ghostWickDoubleCDB_Coeff_eq_channel_sum`,
  `ghostWickTripleCoeff_antisymm`, `ghostWickTripleCoeff_eq_zero_of_symm`,
  `wInftyGhostBilinear_ope_closure`, `printedGhostBilinear_wickCoeffs_eq`,
  `printedGhostBilinear_triplePole_ne_zero_counterexample`.
* Section 4.1 Equations `(4.3)` (`\eqref{G-OPE}`), `(4.12)` (`\eqref{GG-real}`), `(4.13)`, and
  `(4.14a)`--`(4.14d)` (`\eqref{B-const-a}`--`\eqref{B-const-d}`, `arXiv:2306.11693v2`,
  lines 518--655): `fermionicOPESingularTerm_zero_eq`, `fermionicOPESingularTerm_one_eq`,
  `fermionicOPESingular_zero_one_eq`, `fermionicOPESingular_zero_one_match_iff`,
  `fermionicOPESingular_zero_one_eq_realization`, `fermionicOPESingularTerm_one_match_iff`,
  `fermionicOPESingularTerm_one_erratum_counterexample`, `fermionicModeAnticommutator_zero_one_eq`,
  `fermionicModeAnticommutator_pos_zero_one_eq`, `fermionicModeAnticommutator_zero_one_nonempty`.

## Formalization Notes

* Section 4.1 Equations `(4.5)`--`(4.7)` (`\eqref{realization-intro-1}`--`\eqref{realization-ope1}`,
  `arXiv:2306.11693v2`, lines 549--576): with the printed bilinear weights $\alpha(q, k) = q + 2$
  and $\beta(q, k) = k + 1$, the free-ghost Wick contraction produces a non-vanishing triple pole
  $2(q_1 - q_2)(m + 1) (z - w)^{-1}(\bar z - \bar w)^{-3} :\!c_m b_{m + q_1 + q_2 - 2}\!:$
  (equal to $-2 \ne 0$ at $q_1 = 2, q_2 = 3, m = 0$) and a double-pole
  $:\!\bar\partial c_m b_{m + q_1 + q_2 - 2}\!:$ coefficient $2(q_1 - m + 1)(q_2 + 2)$ equal to
  $24 \ne -8$ (and $\ne -10$) at $q_1 = q_2 = 2, m = 0$
  (`printedGhostBilinear_triplePole_ne_zero_counterexample`), whereas the shifted weights
  $\alpha(q, k) = q + k + c, \beta(q, k) = k + c$ cancel the triple pole and close on $w_{1+\infty}$
  (`wInftyGhostBilinear_ope_closure`).
* Section 4.1 Equation `(4.14b)` (`arXiv:2306.11693v2`, lines 644--646): matching the $p = 1$
  fermionic OPE `\eqref{G-OPE}` (`(4.3)`) against `\eqref{GG-real}` (`(4.12)`) requires
  $(q_2 - 1)\tilde B_{q_1, q_2}^{1, 0} + (q_1 - 1)\tilde B_{q_1, q_2}^{1, 1} = -2(q_1 + q_2 - 2)$,
  which with $\tilde B_{q_1, q_2}^{1, 1} = -2$ fixes $\tilde B_{q_1, q_2}^{1, 0} = -2$ (for
  $q_2 \ne 1$), whereas `(4.14b)` prints $-2(2q_1 + q_2 - 3)/(q_2 - 1)$
  (`fermionicOPESingular_zero_one_match_iff`,
  `fermionicOPESingularTerm_one_erratum_counterexample`).
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### Chiral free-ghost Wick-contraction calculus -/

section FreeGhostWickCalculus

variable {R : Type*} [CommRing R]

/-- Channel I ($k = m, l = m + q_1 - 1$) triple-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-3} :\!c_m b_{m + q_1 + q_2 - 2}\!:$ arising from contracting
$\bar\partial_{\bar z} b_{q_1 - 1 + m}(z, \bar z)$ with $\bar\partial_{\bar w} c_{m + q_1 - 1}(w,
\bar w)$ via $\partial_{\bar z}\partial_{\bar w}((\bar z - \bar w)^{-1}) =
-2(\bar z - \bar w)^{-3}$ under `(4.4)` (`\eqref{ghost-OPE}`). -/
def ghostWickChannelITriple (β₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  -2 * (β₁ q₁ m * α₂ q₂ (m + q₁ - 1))

theorem ghostWickChannelITriple_def (β₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelITriple β₁ α₂ q₁ q₂ m = -2 * (β₁ q₁ m * α₂ q₂ (m + q₁ - 1)) :=
  rfl

/-- Channel I ($k = m, l = m + q_1 - 1$) double-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!\bar\partial c_m b_{m + q_1 + q_2 - 2}\!:$, combining
the direct $\alpha_1 \alpha_2$ contraction ($\partial_{\bar w}((\bar z - \bar w)^{-1}) =
(\bar z - \bar w)^{-2}$) and the first Taylor descendant
$c_m(z, \bar z) = c_m(w, \bar w) + (\bar z - \bar w)\bar\partial_{\bar w} c_m(w, \bar w) + \dots$
of the $\beta_1 \alpha_2$ triple pole. -/
def ghostWickChannelIDoubleCB (α₁ β₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - 2 * β₁ q₁ m * α₂ q₂ (m + q₁ - 1)

theorem ghostWickChannelIDoubleCB_def (α₁ β₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelIDoubleCB α₁ β₁ α₂ q₁ q₂ m =
      α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - 2 * β₁ q₁ m * α₂ q₂ (m + q₁ - 1) :=
  rfl

/-- Channel I ($k = m, l = m + q_1 - 1$) double-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!c_m \bar\partial b_{m + q_1 + q_2 - 2}\!:$ from contracting
$\bar\partial_{\bar z} b_{q_1 - 1 + m}(z, \bar z)$ with $c_{m + q_1 - 1}(w, \bar w)$ via
$\partial_{\bar z}((\bar z - \bar w)^{-1}) = -(\bar z - \bar w)^{-2}$. -/
def ghostWickChannelIDoubleCDB (β₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  -β₁ q₁ m * β₂ q₂ (m + q₁ - 1)

theorem ghostWickChannelIDoubleCDB_def (β₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelIDoubleCDB β₁ β₂ q₁ q₂ m = -β₁ q₁ m * β₂ q₂ (m + q₁ - 1) :=
  rfl

/-- Channel II ($l = m, k = m + q_2 - 1$) triple-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-3} :\!c_m b_{m + q_1 + q_2 - 2}\!:$ arising from contracting
$\bar\partial_{\bar z} c_{m + q_2 - 1}(z, \bar z)$ with $\bar\partial_{\bar w} b_{q_2 - 1 + m}(w,
\bar w)$ via $\partial_{\bar z}\partial_{\bar w}(-(\bar z - \bar w)^{-1}) =
2(\bar z - \bar w)^{-3}$. -/
def ghostWickChannelIITriple (α₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  2 * (α₁ q₁ (m + q₂ - 1) * β₂ q₂ m)

theorem ghostWickChannelIITriple_def (α₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelIITriple α₁ β₂ q₁ q₂ m = 2 * (α₁ q₁ (m + q₂ - 1) * β₂ q₂ m) :=
  rfl

/-- Channel II ($l = m, k = m + q_2 - 1$) double-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!\bar\partial c_m b_{m + q_1 + q_2 - 2}\!:$ from contracting
$\bar\partial_{\bar z} c_{m + q_2 - 1}(z, \bar z)$ with $b_{q_2 - 1 + m}(w, \bar w)$ via
$\partial_{\bar z}(-(\bar z - \bar w)^{-1}) = (\bar z - \bar w)^{-2}$. -/
def ghostWickChannelIIDoubleCB (α₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ (m + q₂ - 1) * α₂ q₂ m

theorem ghostWickChannelIIDoubleCB_def (α₁ α₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelIIDoubleCB α₁ α₂ q₁ q₂ m = α₁ q₁ (m + q₂ - 1) * α₂ q₂ m :=
  rfl

/-- Channel II ($l = m, k = m + q_2 - 1$) double-pole coefficient at
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!c_m \bar\partial b_{m + q_1 + q_2 - 2}\!:$, combining
the first Taylor descendant $b_{m + q_1 + q_2 - 2}(z, \bar z) = b_{m + q_1 + q_2 - 2}(w, \bar w)
+ (\bar z - \bar w)\bar\partial_{\bar w} b_{m + q_1 + q_2 - 2}(w, \bar w) + \dots$ of the
$\alpha_1 \beta_2$ triple pole and the direct $\beta_1 \beta_2$ contraction
($\partial_{\bar w}(-(\bar z - \bar w)^{-1}) = -(\bar z - \bar w)^{-2}$). -/
def ghostWickChannelIIDoubleCDB (α₁ β₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  2 * α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ (m + q₂ - 1) * β₂ q₂ m

theorem ghostWickChannelIIDoubleCDB_def (α₁ β₁ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickChannelIIDoubleCDB α₁ β₁ β₂ q₁ q₂ m =
      2 * α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ (m + q₂ - 1) * β₂ q₂ m :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-3} :\!c_m b_{m + q_1 + q_2 - 2}\!:$ in the OPE
$J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickTripleCoeff (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  2 * (α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ m * α₂ q₂ (m + q₁ - 1))

theorem ghostWickTripleCoeff_def (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickTripleCoeff α₁ β₁ α₂ β₂ q₁ q₂ m =
      2 * (α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ m * α₂ q₂ (m + q₁ - 1)) :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!\bar\partial c_m b_{m + q_1 + q_2 - 2}\!:$ in the OPE
$J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickDoubleCB_Coeff (α₁ β₁ α₂ _β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - 2 * β₁ q₁ m * α₂ q₂ (m + q₁ - 1) +
    α₁ q₁ (m + q₂ - 1) * α₂ q₂ m

theorem ghostWickDoubleCB_Coeff_def (α₁ β₁ α₂ _β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickDoubleCB_Coeff α₁ β₁ α₂ _β₂ q₁ q₂ m =
      α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - 2 * β₁ q₁ m * α₂ q₂ (m + q₁ - 1) +
        α₁ q₁ (m + q₂ - 1) * α₂ q₂ m :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-2} :\!c_m \bar\partial b_{m + q_1 + q_2 - 2}\!:$ in the OPE
$J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickDoubleCDB_Coeff (α₁ β₁ _α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  -β₁ q₁ m * β₂ q₂ (m + q₁ - 1) + 2 * α₁ q₁ (m + q₂ - 1) * β₂ q₂ m -
    β₁ q₁ (m + q₂ - 1) * β₂ q₂ m

theorem ghostWickDoubleCDB_Coeff_def (α₁ β₁ _α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickDoubleCDB_Coeff α₁ β₁ _α₂ β₂ q₁ q₂ m =
      -β₁ q₁ m * β₂ q₂ (m + q₁ - 1) + 2 * α₁ q₁ (m + q₂ - 1) * β₂ q₂ m -
        β₁ q₁ (m + q₂ - 1) * β₂ q₂ m :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-1} :\!\bar\partial^2 c_m b_{m + q_1 + q_2 - 2}\!:$ in the OPE
$J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickSingleD2CB_Coeff (α₁ β₁ α₂ _β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - β₁ q₁ m * α₂ q₂ (m + q₁ - 1)

theorem ghostWickSingleD2CB_Coeff_def (α₁ β₁ α₂ _β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickSingleD2CB_Coeff α₁ β₁ α₂ _β₂ q₁ q₂ m =
      α₁ q₁ m * α₂ q₂ (m + q₁ - 1) - β₁ q₁ m * α₂ q₂ (m + q₁ - 1) :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-1} :\!\bar\partial c_m \bar\partial b_{m + q_1 + q_2 - 2}\!:$
in the OPE $J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickSingleDCDB_Coeff (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ m * β₂ q₂ (m + q₁ - 1) - β₁ q₁ m * β₂ q₂ (m + q₁ - 1) +
    α₁ q₁ (m + q₂ - 1) * α₂ q₂ m - β₁ q₁ (m + q₂ - 1) * α₂ q₂ m

theorem ghostWickSingleDCDB_Coeff_def (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickSingleDCDB_Coeff α₁ β₁ α₂ β₂ q₁ q₂ m =
      α₁ q₁ m * β₂ q₂ (m + q₁ - 1) - β₁ q₁ m * β₂ q₂ (m + q₁ - 1) +
        α₁ q₁ (m + q₂ - 1) * α₂ q₂ m - β₁ q₁ (m + q₂ - 1) * α₂ q₂ m :=
  rfl

/-- Total chiral free-ghost Wick-contraction coefficient of
$(z - w)^{-1}(\bar z - \bar w)^{-1} :\!c_m \bar\partial^2 b_{m + q_1 + q_2 - 2}\!:$ in the OPE
$J_1(z, \bar z) J_2(w, \bar w)$ of two normal-ordered $(b, c)$ bilinears. -/
def ghostWickSingleCD2B_Coeff (α₁ β₁ _α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) : R :=
  α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ (m + q₂ - 1) * β₂ q₂ m

theorem ghostWickSingleCD2B_Coeff_def (α₁ β₁ _α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickSingleCD2B_Coeff α₁ β₁ _α₂ β₂ q₁ q₂ m =
      α₁ q₁ (m + q₂ - 1) * β₂ q₂ m - β₁ q₁ (m + q₂ - 1) * β₂ q₂ m :=
  rfl

/-- Decomposition of `ghostWickTripleCoeff` as the sum of Channel I and Channel II contractions. -/
theorem ghostWickTripleCoeff_eq_channel_sum (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickTripleCoeff α₁ β₁ α₂ β₂ q₁ q₂ m =
      ghostWickChannelITriple β₁ α₂ q₁ q₂ m + ghostWickChannelIITriple α₁ β₂ q₁ q₂ m := by
  rw [ghostWickTripleCoeff_def, ghostWickChannelITriple_def, ghostWickChannelIITriple_def]
  ring

/-- Decomposition of `ghostWickDoubleCB_Coeff` as the sum of Channel I and Channel II
contractions. -/
theorem ghostWickDoubleCB_Coeff_eq_channel_sum (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickDoubleCB_Coeff α₁ β₁ α₂ β₂ q₁ q₂ m =
      ghostWickChannelIDoubleCB α₁ β₁ α₂ q₁ q₂ m + ghostWickChannelIIDoubleCB α₁ α₂ q₁ q₂ m := by
  rw [ghostWickDoubleCB_Coeff_def, ghostWickChannelIDoubleCB_def, ghostWickChannelIIDoubleCB_def]

/-- Decomposition of `ghostWickDoubleCDB_Coeff` as the sum of Channel I and Channel II
contractions. -/
theorem ghostWickDoubleCDB_Coeff_eq_channel_sum (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickDoubleCDB_Coeff α₁ β₁ α₂ β₂ q₁ q₂ m =
      ghostWickChannelIDoubleCDB β₁ β₂ q₁ q₂ m +
        ghostWickChannelIIDoubleCDB α₁ β₁ β₂ q₁ q₂ m := by
  rw [ghostWickDoubleCDB_Coeff_def, ghostWickChannelIDoubleCDB_def, ghostWickChannelIIDoubleCDB_def]
  ring

/-- Antisymmetry of `ghostWickTripleCoeff` under exchanging the two Grassmann-even ghost-bilinear
currents $(J_1, q_1) \leftrightarrow (J_2, q_2)$. -/
theorem ghostWickTripleCoeff_antisymm (α₁ β₁ α₂ β₂ : ℤ → ℤ → R) (q₁ q₂ m : ℤ) :
    ghostWickTripleCoeff α₂ β₂ α₁ β₁ q₂ q₁ m = -ghostWickTripleCoeff α₁ β₁ α₂ β₂ q₁ q₂ m := by
  rw [ghostWickTripleCoeff_def, ghostWickTripleCoeff_def]
  ring

/-- Cancellation of the $(\bar z - \bar w)^{-3}$ triple pole: whenever $\beta(q, m)$ is independent
of $q$ and $\alpha(q, k)$ depends only on $q + k$, Channel I and Channel II cancel identically for
all $q_1, q_2, m$. -/
theorem ghostWickTripleCoeff_eq_zero_of_symm (α β : ℤ → ℤ → R)
    (hβ : ∀ q₁ q₂ k, β q₁ k = β q₂ k)
    (hα : ∀ q₁ k₁ q₂ k₂, q₁ + k₁ = q₂ + k₂ → α q₁ k₁ = α q₂ k₂)
    (q₁ q₂ m : ℤ) :
    ghostWickTripleCoeff α β α β q₁ q₂ m = 0 := by
  rw [ghostWickTripleCoeff_def, hβ q₂ q₁ m,
    hα q₁ (m + q₂ - 1) q₂ (m + q₁ - 1) (by ring)]
  ring

/-- Exact positive $w_{1+\infty}$ bilinear OPE closure: for $\alpha(q, k) = q + k + c$ and
$\beta(q, k) = k + c$, the $(\bar z - \bar w)^{-3}$ triple pole vanishes identically, the
$(\bar z - \bar w)^{-2}$ double-pole coefficients equal $(q_1 + q_2) \alpha(q_1 + q_2 - 1, m)$
and $(q_1 + q_2) \beta(q_1 + q_2 - 1, m)$, and the three $(\bar z - \bar w)^{-1}$ descendant
coefficients equal $q_1 \alpha(q_1 + q_2 - 1, m)$,
$q_1 (\alpha(q_1 + q_2 - 1, m) + \beta(q_1 + q_2 - 1, m))$, and $q_1 \beta(q_1 + q_2 - 1, m)$,
matching $(q_1 + q_2) w^{q_1 + q_2 - 1} / (\bar z - \bar w)^2 +
q_1 \bar\partial w^{q_1 + q_2 - 1} / (\bar z - \bar w)$ term-for-term. -/
theorem wInftyGhostBilinear_ope_closure (c : R) (q₁ q₂ m : ℤ) :
    let α : ℤ → ℤ → R := fun q k ↦ (q : R) + (k : R) + c
    let β : ℤ → ℤ → R := fun _ k ↦ (k : R) + c
    ghostWickTripleCoeff α β α β q₁ q₂ m = 0 ∧
    ghostWickDoubleCB_Coeff α β α β q₁ q₂ m = ((q₁ : R) + (q₂ : R)) * α (q₁ + q₂ - 1) m ∧
    ghostWickDoubleCDB_Coeff α β α β q₁ q₂ m = ((q₁ : R) + (q₂ : R)) * β (q₁ + q₂ - 1) m ∧
    ghostWickSingleD2CB_Coeff α β α β q₁ q₂ m = (q₁ : R) * α (q₁ + q₂ - 1) m ∧
    ghostWickSingleDCDB_Coeff α β α β q₁ q₂ m =
      (q₁ : R) * (α (q₁ + q₂ - 1) m + β (q₁ + q₂ - 1) m) ∧
    ghostWickSingleCD2B_Coeff α β α β q₁ q₂ m = (q₁ : R) * β (q₁ + q₂ - 1) m := by
  dsimp only
  rw [ghostWickTripleCoeff_def, ghostWickDoubleCB_Coeff_def, ghostWickDoubleCDB_Coeff_def,
    ghostWickSingleD2CB_Coeff_def, ghostWickSingleDCDB_Coeff_def, ghostWickSingleCD2B_Coeff_def]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Closed-form evaluation of `ghostWickTripleCoeff`, `ghostWickDoubleCB_Coeff`, and
`ghostWickDoubleCDB_Coeff` for the printed `(4.5)`--`(4.6)` bilinear weights
$\alpha(q, k) = q + 2$ and $\beta(q, k) = k + 1$. -/
theorem printedGhostBilinear_wickCoeffs_eq (q₁ q₂ m : ℤ) :
    let α_printed : ℤ → ℤ → R := fun q _ ↦ (q : R) + 2
    let β_printed : ℤ → ℤ → R := fun _ k ↦ (k : R) + 1
    ghostWickTripleCoeff α_printed β_printed α_printed β_printed q₁ q₂ m =
      2 * ((q₁ : R) - (q₂ : R)) * ((m : R) + 1) ∧
    ghostWickDoubleCB_Coeff α_printed β_printed α_printed β_printed q₁ q₂ m =
      2 * ((q₁ : R) - (m : R) + 1) * ((q₂ : R) + 2) ∧
    ghostWickDoubleCDB_Coeff α_printed β_printed α_printed β_printed q₁ q₂ m =
      ((m : R) + 1) * ((q₁ : R) - (q₂ : R) - 2 * (m : R) + 4) := by
  dsimp only
  rw [ghostWickTripleCoeff_def, ghostWickDoubleCB_Coeff_def, ghostWickDoubleCDB_Coeff_def]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- Counterexample refuting `(4.5)`--`(4.7)` (`\eqref{realization-intro-1}`--
`\eqref{realization-ope1}`): with the printed weights $\alpha(q, k) = q + 2$ and
$\beta(q, k) = k + 1$, `ghostWickTripleCoeff = 2 * (q₁ - q₂) * (m + 1)` is strictly nonzero at
$(q_1, q_2, m) = (2, 3, 0)$ (`= -2 ≠ 0`), and even at $(q_1, q_2, m) = (2, 2, 0)$ where the triple
pole vanishes, `ghostWickDoubleCB_Coeff = 24 ≠ -8` (and `≠ -10`). -/
theorem printedGhostBilinear_triplePole_ne_zero_counterexample :
    let α_printed : ℤ → ℤ → ℂ := fun q _ ↦ (q : ℂ) + 2
    let β_printed : ℤ → ℤ → ℂ := fun _ k ↦ (k : ℂ) + 1
    (∀ q₁ q₂ m : ℤ,
      ghostWickTripleCoeff α_printed β_printed α_printed β_printed q₁ q₂ m =
        2 * ((q₁ : ℂ) - (q₂ : ℂ)) * ((m : ℂ) + 1)) ∧
    ghostWickTripleCoeff α_printed β_printed α_printed β_printed 2 3 0 = -2 ∧
    ghostWickTripleCoeff α_printed β_printed α_printed β_printed 2 3 0 ≠ 0 ∧
    ghostWickDoubleCB_Coeff α_printed β_printed α_printed β_printed 2 2 0 = 24 ∧
    ghostWickDoubleCB_Coeff α_printed β_printed α_printed β_printed 2 2 0 ≠
      -((2 : ℂ) + 2 - 2) * ((2 : ℂ) + 2 - 2 + 2) ∧
    ghostWickDoubleCB_Coeff α_printed β_printed α_printed β_printed 2 2 0 ≠ (-10 : ℂ) := by
  dsimp only
  have htriple : ∀ q₁ q₂ m : ℤ,
      ghostWickTripleCoeff (fun q _ ↦ (q : ℂ) + 2) (fun _ k ↦ (k : ℂ) + 1)
          (fun q _ ↦ (q : ℂ) + 2) (fun _ k ↦ (k : ℂ) + 1) q₁ q₂ m =
        2 * ((q₁ : ℂ) - (q₂ : ℂ)) * ((m : ℂ) + 1) :=
    fun q₁ q₂ m ↦ (printedGhostBilinear_wickCoeffs_eq (R := ℂ) q₁ q₂ m).1
  refine ⟨htriple, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htriple 2 3 0]
    norm_num
  · rw [htriple 2 3 0]
    norm_num
  · rw [(printedGhostBilinear_wickCoeffs_eq (R := ℂ) 2 2 0).2.1]
    norm_num
  · rw [(printedGhostBilinear_wickCoeffs_eq (R := ℂ) 2 2 0).2.1]
    norm_num
  · rw [(printedGhostBilinear_wickCoeffs_eq (R := ℂ) 2 2 0).2.1]
    norm_num

end FreeGhostWickCalculus

/-! ### Complete $p \in \{0, 1\}$ pole matching (`\eqref{G-OPE}` vs `\eqref{GG-real}`) -/

section FermionicPoleMatching

/-- Explicit evaluation of the $p = 0$ fermionic singular OPE term
`fermionicOPESingularTerm q₁ q₂ 0 B B_tilde W_out W_tilde_out z zBar w wBar` (`(4.3)` =
`\eqref{G-OPE}` at $p = 0$). -/
theorem fermionicOPESingularTerm_zero_eq (q₁ q₂ : ℂ) (B B_tilde : ℕ → ℂ)
    (W_out W_tilde_out : ℂ → ℂ → ℂ) (z zBar w wBar : ℂ) :
    fermionicOPESingularTerm q₁ q₂ 0 B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        ((B 0 * W_out w wBar + B_tilde 0 * W_tilde_out w wBar) * (zBar - wBar)⁻¹) := by
  rw [fermionicOPESingularTerm_def]
  simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, Nat.cast_zero, sub_zero, ascPoch_zero, Nat.sub_zero, descPoch_zero,
    iteratedDeriv_zero, mul_one, one_mul]
  ring

/-- Explicit Laurent expansion of the $p = 1$ fermionic singular OPE term
`fermionicOPESingularTerm q₁ q₂ 1 B B_tilde W_out W_tilde_out z zBar w wBar` (`(4.3)` =
`\eqref{G-OPE}` at $p = 1$) in powers of $(\bar z - \bar w)^{-2}$ and $(\bar z - \bar w)^{-1}$. -/
theorem fermionicOPESingularTerm_one_eq (q₁ q₂ : ℂ) (B B_tilde : ℕ → ℂ)
    {W_out W_tilde_out : ℂ → ℂ → ℂ} {z zBar w wBar : ℂ} (hzwBar : zBar ≠ wBar)
    (hW : DifferentiableAt ℂ (W_out w) wBar)
    (hWT : DifferentiableAt ℂ (W_tilde_out w) wBar) :
    fermionicOPESingularTerm q₁ q₂ 1 B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        (-(2 * (q₂ - 1) * (B 0 * W_out w wBar - B_tilde 0 * W_tilde_out w wBar) +
            2 * (q₁ - 1) * (B 1 * W_out w wBar - B_tilde 1 * W_tilde_out w wBar)) *
              ((zBar - wBar) ^ 2)⁻¹ -
          2 * (q₁ - 1) * (B 1 * deriv (W_out w) wBar - B_tilde 1 * deriv (W_tilde_out w) wBar) *
            (zBar - wBar)⁻¹) := by
  have hsub_ne : zBar - wBar ≠ 0 := sub_ne_zero.mpr hzwBar
  have h0_eval :
      iteratedDeriv 1
        (fun u ↦ iteratedDeriv 0
          (fun v ↦ (B 0 * W_out w v + (-1 : ℂ) ^ 1 * B_tilde 0 * W_tilde_out w v) / (u - v))
          wBar)
        zBar =
      -(B 0 * W_out w wBar - B_tilde 0 * W_tilde_out w wBar) * ((zBar - wBar) ^ 2)⁻¹ := by
    simp only [iteratedDeriv_zero, iteratedDeriv_one, pow_one, neg_one_mul]
    have hfn :
        (fun u ↦ (B 0 * W_out w wBar + -B_tilde 0 * W_tilde_out w wBar) / (u - wBar)) =
        (fun u ↦ (B 0 * W_out w wBar - B_tilde 0 * W_tilde_out w wBar) * (u - wBar)⁻¹) := by
      funext u; ring
    have hinv := iteratedDeriv_inv_sub_left 1 hzwBar
    rw [iteratedDeriv_one] at hinv
    rw [hfn, deriv_const_mul_field, hinv,
      show (zBar - wBar) ^ (-((1 : ℕ) : ℤ) - 1) = ((zBar - wBar) ^ 2)⁻¹ by
        rw [show (-((1 : ℕ) : ℤ) - 1) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
    ring
  have h1_eval :
      iteratedDeriv 0
        (fun u ↦ iteratedDeriv 1
          (fun v ↦ (B 1 * W_out w v + (-1 : ℂ) ^ 1 * B_tilde 1 * W_tilde_out w v) / (u - v))
          wBar)
        zBar =
      (B 1 * deriv (W_out w) wBar - B_tilde 1 * deriv (W_tilde_out w) wBar) * (zBar - wBar)⁻¹ +
        (B 1 * W_out w wBar - B_tilde 1 * W_tilde_out w wBar) * ((zBar - wBar) ^ 2)⁻¹ := by
    simp only [iteratedDeriv_zero, iteratedDeriv_one, pow_one, neg_one_mul]
    let g : ℂ → ℂ := fun v ↦ B 1 * W_out w v - B_tilde 1 * W_tilde_out w v
    have hg_diff : DifferentiableAt ℂ g wBar :=
      (hW.const_mul (B 1)).sub (hWT.const_mul (B_tilde 1))
    have hd_inv : DifferentiableAt ℂ (fun v : ℂ ↦ (zBar - v)⁻¹) wBar :=
      ((differentiableAt_const zBar).sub differentiableAt_id).inv hsub_ne
    have hfn :
        (fun v ↦ (B 1 * W_out w v + -B_tilde 1 * W_tilde_out w v) / (zBar - v)) =
        g * (fun v ↦ (zBar - v)⁻¹) := by
      funext v; dsimp [g, Pi.mul_apply]; rw [div_eq_mul_inv]; ring
    have hderiv_g : deriv g wBar =
        B 1 * deriv (W_out w) wBar - B_tilde 1 * deriv (W_tilde_out w) wBar := by
      have hg_sub : g = (fun v ↦ B 1 * W_out w v) - (fun v ↦ B_tilde 1 * W_tilde_out w v) :=
        funext fun _ ↦ rfl
      rw [hg_sub, deriv_sub (hW.const_mul (B 1)) (hWT.const_mul (B_tilde 1)),
        deriv_const_mul_field, deriv_const_mul_field]
    rw [hfn, deriv_mul hg_diff hd_inv, deriv_inv_sub_right hzwBar, hderiv_g,
      show (zBar - wBar) ^ (-2 : ℤ) = ((zBar - wBar) ^ 2)⁻¹ by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]]
  rw [fermionicOPESingularTerm_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h0_eval, h1_eval]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero,
    Nat.cast_one, sub_zero, ascPoch_zero, ascPoch_one, descPoch_zero, descPoch_one,
    pow_zero, pow_one]
  ring

/-- Exact $p = 1$ pole-matching equivalence (`\eqref{GG-real}` `(4.12)` vs `\eqref{G-OPE}` `(4.3)`
at $p = 1$): setting $B_{q_1, q_2}^{1, 0} = B_{q_1, q_2}^{1, 1} = 0$, the $p = 1$ fermionic OPE
term $\frac{\kappa}{2} \mathrm{fermionicOPESingularTerm}(q_1, q_2, 1)$ matches the
$\doublewidetilde{W}$-sector of `\eqref{GG-real}`,
$-2\kappa \frac{q_1 + q_2 - 2}{(\bar z - \bar w)^2} \doublewidetilde{W}
- 2\kappa \frac{q_1 - 1}{\bar z - \bar w} \partial_{\bar w}\doublewidetilde{W}$,
iff $(q_1 - 1) \tilde B_{q_1, q_2}^{1, 1} = -2(q_1 - 1)$ and
$(q_2 - 1) \tilde B_{q_1, q_2}^{1, 0} + (q_1 - 1) \tilde B_{q_1, q_2}^{1, 1} = -2(q_1 + q_2 - 2)$,
which holds uniquely for $q_1, q_2 \ne 1$ at
$\tilde B_{q_1, q_2}^{1, 0} = \tilde B_{q_1, q_2}^{1, 1} = -2$. -/
theorem fermionicOPESingularTerm_one_match_iff {q₁ q₂ : ℂ} (hq₁ : q₁ ≠ 1) (hq₂ : q₂ ≠ 1)
    (B_tilde : ℕ → ℂ) :
    ((q₂ - 1) * B_tilde 0 + (q₁ - 1) * B_tilde 1 = -2 * (q₁ + q₂ - 2) ∧
      (q₁ - 1) * B_tilde 1 = -2 * (q₁ - 1)) ↔
    (B_tilde 0 = -2 ∧ B_tilde 1 = -2) := by
  have hq₁_ne : q₁ - 1 ≠ 0 := sub_ne_zero.mpr hq₁
  have hq₂_ne : q₂ - 1 ≠ 0 := sub_ne_zero.mpr hq₂
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨by rw [h0, h1]; ring, by rw [h1]; ring⟩⟩
  have hB1 : B_tilde 1 = -2 := by
    have : (q₁ - 1) * (B_tilde 1 + 2) = 0 := by linear_combination h1
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hq₁_ne)
  have hB0 : B_tilde 0 = -2 := by
    rw [hB1] at h0
    have : (q₂ - 1) * (B_tilde 0 + 2) = 0 := by linear_combination h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hq₂_ne)
  exact ⟨hB0, hB1⟩

/-- Concrete counterexample at $q_1 = q_2 = 2$ showing that substituting `(4.14b)`
$\tilde B_{q_1, q_2}^{1, 0} = -2(2q_1 + q_2 - 3)/(q_2 - 1) = -6$ together with `(4.14d)`
$\tilde B_{q_1, q_2}^{1, 1} = -2$ into the $p = 1$ fermionic OPE yields
$(q_2 - 1)\tilde B^{1,0} + (q_1 - 1)\tilde B^{1,1} = -8 \ne -4 = -2(q_1 + q_2 - 2)$. -/
theorem fermionicOPESingularTerm_one_erratum_counterexample :
    let q₁ : ℂ := 2
    let q₂ : ℂ := 2
    let B_tilde_printed : ℕ → ℂ
      | 0 => -2 * (2 * q₁ + q₂ - 3) / (q₂ - 1)
      | 1 => -2
      | _ => 0
    (q₂ - 1) * B_tilde_printed 0 + (q₁ - 1) * B_tilde_printed 1 ≠ -2 * (q₁ + q₂ - 2) := by
  norm_num

/-- Complete Laurent expansion of the $p \in \{0, 1\}$ fermionic singular OPE
`fermionicOPESingular q₁ q₂ {0, 1} κ B B_tilde W_out W_tilde_out z zBar w wBar` (`(4.3)` =
`\eqref{G-OPE}` summed over $p \in \{0, 1\}$) in powers of $(\bar z - \bar w)^{-2}$ and
$(\bar z - \bar w)^{-1}$. -/
theorem fermionicOPESingular_zero_one_eq (q₁ q₂ : ℂ) (κ : ℕ → ℂ)
    (B B_tilde : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    {z zBar w wBar : ℂ} (hzwBar : zBar ≠ wBar)
    (hW₁ : DifferentiableAt ℂ (W_out 1 w) wBar)
    (hWT₁ : DifferentiableAt ℂ (W_tilde_out 1 w) wBar) :
    fermionicOPESingular q₁ q₂ {0, 1} κ B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        (-κ 1 *
          ((q₂ - 1) * (B 1 0 * W_out 1 w wBar - B_tilde 1 0 * W_tilde_out 1 w wBar) +
            (q₁ - 1) * (B 1 1 * W_out 1 w wBar - B_tilde 1 1 * W_tilde_out 1 w wBar)) *
          ((zBar - wBar) ^ 2)⁻¹ +
        ((κ 0 / 2) * (B 0 0 * W_out 0 w wBar + B_tilde 0 0 * W_tilde_out 0 w wBar) -
          κ 1 * (q₁ - 1) *
            (B 1 1 * deriv (W_out 1 w) wBar -
              B_tilde 1 1 * deriv (W_tilde_out 1 w) wBar)) *
          (zBar - wBar)⁻¹) := by
  rw [fermionicOPESingular_def, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1),
    fermionicOPESingularTerm_zero_eq,
    fermionicOPESingularTerm_one_eq q₁ q₂ (B 1) (B_tilde 1) hzwBar hW₁ hWT₁]
  ring

/-- Complete $p \in \{0, 1\}$ pole-matching equivalence (`\eqref{G-OPE}` `(4.3)` vs
`\eqref{GG-real}` `(4.12)`): for $q_1 \ne 1$, $q_2 \ne 1$, and $\kappa_0 = \kappa_1 = \kappa \ne 0$,
matching the $p \in \{0, 1\}$ singular OPE coefficients of `\eqref{G-OPE}` against the
ghost-realization OPE `\eqref{GG-real}` holds if and only if
$B_{q_1, q_2}^{0, 0} = 4$, $\tilde B_{q_1, q_2}^{0, 0} = 0$,
$B_{q_1, q_2}^{1, 0} = B_{q_1, q_2}^{1, 1} = 0$, and
$\tilde B_{q_1, q_2}^{1, 0} = \tilde B_{q_1, q_2}^{1, 1} = -2$. -/
theorem fermionicOPESingular_zero_one_match_iff {q₁ q₂ κ : ℂ}
    (hq₁ : q₁ ≠ 1) (hq₂ : q₂ ≠ 1) (hκ : κ ≠ 0)
    (B B_tilde : ℕ → ℕ → ℂ) :
    ((κ / 2) * B 0 0 = 2 * κ ∧
      (κ / 2) * B_tilde 0 0 = 0 ∧
      -κ * ((q₂ - 1) * B 1 0 + (q₁ - 1) * B 1 1) = 0 ∧
      -κ * (q₁ - 1) * B 1 1 = 0 ∧
      κ * ((q₂ - 1) * B_tilde 1 0 + (q₁ - 1) * B_tilde 1 1) = -2 * κ * (q₁ + q₂ - 2) ∧
      κ * (q₁ - 1) * B_tilde 1 1 = -2 * κ * (q₁ - 1)) ↔
    (B 0 0 = 4 ∧ B_tilde 0 0 = 0 ∧
      B 1 0 = 0 ∧ B 1 1 = 0 ∧
      B_tilde 1 0 = -2 ∧ B_tilde 1 1 = -2) := by
  have hq₁_ne : q₁ - 1 ≠ 0 := sub_ne_zero.mpr hq₁
  have hq₂_ne : q₂ - 1 ≠ 0 := sub_ne_zero.mpr hq₂
  have hκ_half_ne : κ / 2 ≠ 0 := div_ne_zero hκ two_ne_zero
  refine ⟨fun ⟨hB0, hBT0, hB10, hB11, hBT10, hBT11⟩ ↦ ?_,
    fun ⟨hB0, hBT0, hB10, hB11, hBT10, hBT11⟩ ↦ ?_⟩
  · have hB00 : B 0 0 = 4 := by
      have hmul : (κ / 2) * (B 0 0 - 4) = 0 := by linear_combination hB0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hκ_half_ne)
    have hBT00 : B_tilde 0 0 = 0 :=
      (mul_eq_zero.mp hBT0).resolve_left hκ_half_ne
    have hB11' : B 1 1 = 0 := by
      have hnegκ : -κ ≠ 0 := neg_ne_zero.mpr hκ
      have h1 : (q₁ - 1) * B 1 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination hB11 : (-κ) * ((q₁ - 1) * B 1 1) = 0)).resolve_left
          hnegκ
      exact (mul_eq_zero.mp h1).resolve_left hq₁_ne
    have hB10' : B 1 0 = 0 := by
      rw [hB11'] at hB10
      have hnegκ : -κ ≠ 0 := neg_ne_zero.mpr hκ
      have h0 : (q₂ - 1) * B 1 0 = 0 :=
        (mul_eq_zero.mp (by linear_combination hB10 : (-κ) * ((q₂ - 1) * B 1 0) = 0)).resolve_left
          hnegκ
      exact (mul_eq_zero.mp h0).resolve_left hq₂_ne
    have hBT1_pair : B_tilde 1 0 = -2 ∧ B_tilde 1 1 = -2 := by
      refine (fermionicOPESingularTerm_one_match_iff hq₁ hq₂ (B_tilde 1)).mp ⟨?_, ?_⟩
      · apply mul_left_cancel₀ hκ
        linear_combination hBT10
      · apply mul_left_cancel₀ hκ
        linear_combination hBT11
    exact ⟨hB00, hBT00, hB10', hB11', hBT1_pair.1, hBT1_pair.2⟩
  · rw [hB0, hBT0, hB10, hB11, hBT10, hBT11]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Substituting the unique matched structure constants $B^{0, 0} = 4, \tilde B^{0, 0} = 0,
B^{1, 0} = B^{1, 1} = 0, \tilde B^{1, 0} = \tilde B^{1, 1} = -2$ with $\kappa_0 = \kappa_1 = \kappa$
into `fermionicOPESingular q₁ q₂ {0, 1}` reproduces the ghost-realization OPE `\eqref{GG-real}`
(`(4.12)`). -/
theorem fermionicOPESingular_zero_one_eq_realization (q₁ q₂ κ : ℂ) (κ_fn : ℕ → ℂ)
    (hκ₀ : κ_fn 0 = κ) (hκ₁ : κ_fn 1 = κ)
    (B B_tilde : ℕ → ℕ → ℂ)
    (hB00 : B 0 0 = 4) (hBT00 : B_tilde 0 0 = 0)
    (hB10 : B 1 0 = 0) (hB11 : B 1 1 = 0)
    (hBT10 : B_tilde 1 0 = -2) (hBT11 : B_tilde 1 1 = -2)
    (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    {z zBar w wBar : ℂ} (hzwBar : zBar ≠ wBar)
    (hW₁ : DifferentiableAt ℂ (W_out 1 w) wBar)
    (hWT₁ : DifferentiableAt ℂ (W_tilde_out 1 w) wBar) :
    fermionicOPESingular q₁ q₂ {0, 1} κ_fn B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        (-2 * κ * (q₁ + q₂ - 2) * W_tilde_out 1 w wBar * ((zBar - wBar) ^ 2)⁻¹ +
          (2 * κ * W_out 0 w wBar -
            2 * κ * (q₁ - 1) * deriv (W_tilde_out 1 w) wBar) *
            (zBar - wBar)⁻¹) := by
  rw [fermionicOPESingular_zero_one_eq q₁ q₂ κ_fn B B_tilde W_out W_tilde_out hzwBar hW₁ hWT₁,
    hκ₀, hκ₁, hB00, hBT00, hB10, hB11, hBT10, hBT11]
  ring

private lemma fermionicModeCoeff_zero_one_matched (q₁ q₂ m n : ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    (hB00 : B 0 0 = 4) (hBT00 : B_tilde 0 0 = 0)
    (hB10 : B 1 0 = 0) (hB11 : B 1 1 = 0)
    (hBT10 : B_tilde 1 0 = -2) (hBT11 : B_tilde 1 1 = -2) :
    fermionicModeCoeff q₁ q₂ m n 0 (B 0) = 4 ∧
    fermionicModeCoeff q₁ q₂ m n 0 (B_tilde 0) = 0 ∧
    fermionicModeCoeff q₁ q₂ m n 1 (B 1) = 0 ∧
    fermionicModeCoeff q₁ q₂ m n 1 (B_tilde 1) = 4 * (m * (q₂ - 1) - n * (q₁ - 1)) := by
  have hB0_eq : fermionicModeCoeff q₁ q₂ m n 0 (B 0) =
      fermionicModeCoeff q₁ q₂ m n 0 (fun _ ↦ 4) := by
    rw [fermionicModeCoeff_def, fermionicModeCoeff_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : x = 0 := Finset.mem_singleton.mp (by simpa using hx)
    rw [hx0, hB00]
  have hBT0_eq : fermionicModeCoeff q₁ q₂ m n 0 (B_tilde 0) =
      fermionicModeCoeff q₁ q₂ m n 0 (fun _ ↦ 0) := by
    rw [fermionicModeCoeff_def, fermionicModeCoeff_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx0 : x = 0 := Finset.mem_singleton.mp (by simpa using hx)
    rw [hx0, hBT00]
  have hB1_eq : fermionicModeCoeff q₁ q₂ m n 1 (B 1) =
      fermionicModeCoeff q₁ q₂ m n 1 (fun _ ↦ 0) := by
    rw [fermionicModeCoeff_def, fermionicModeCoeff_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases (by simpa [Finset.range_add_one] using hx : x = 1 ∨ x = 0) with rfl | rfl
    · rw [hB11]
    · rw [hB10]
  have hBT1_eq : fermionicModeCoeff q₁ q₂ m n 1 (B_tilde 1) =
      fermionicModeCoeff q₁ q₂ m n 1 (fun _ ↦ -2) := by
    rw [fermionicModeCoeff_def, fermionicModeCoeff_def]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rcases (by simpa [Finset.range_add_one] using hx : x = 1 ∨ x = 0) with rfl | rfl
    · rw [hBT11]
    · rw [hBT10]
  rw [hB0_eq, hBT0_eq, hB1_eq, hBT1_eq,
    fermionicModeCoeff_const_eq, fermionicModeCoeff_const_eq,
    fermionicModeCoeff_const_eq, fermionicModeCoeff_const_eq,
    structureN_zero, structureN_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Radial-ordered 2D contour anticommutator at `pSet = {0, 1}` with the unique matched structure
constants $B^{0, 0} = 4, \tilde B^{0, 0} = 0, B^{1, 0} = B^{1, 1} = 0,
\tilde B^{1, 0} = \tilde B^{1, 1} = -2$, reproducing the mode anticommutator `(4.13)`:
$-\bigl(2\kappa_0 \widetilde{W}_{m+n} - 2\kappa_1 (m(q_2 - 1) - n(q_1 - 1))
\doublewidetilde{W}_{m+n}\bigr)$. -/
theorem fermionicModeAnticommutator_zero_one_eq {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    (hB00 : B 0 0 = 4) (hBT00 : B_tilde 0 0 = 0)
    (hB10 : B 1 0 = 0) (hB11 : B 1 1 = 0)
    (hBT10 : B_tilde 1 0 = -2) (hBT11 : B_tilde 1 1 = -2)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ ({0, 1} : Finset ℕ), k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          -(fermionicOPESingular q₁ q₂ {0, 1} κ B B_tilde W_out W_tilde_out z zBar w' wBar) +
            R_reg z zBar w' wBar) w =
      -(2 * κ 0 * W_shifted 0 (k₁ + k₂ - 1) w -
        2 * κ 1 * (m * (q₂ - 1) - n * (q₁ - 1)) *
          W_tilde_shifted 1 (k₁ + k₂ - 2) w) := by
  obtain ⟨hcB0, hcBT0, hcB1, hcBT1⟩ :=
    fermionicModeCoeff_zero_one_matched q₁ q₂ m n B B_tilde hB00 hBT00 hB10 hB11 hBT10 hBT11
  rw [twoDCommutatorRadial_fermionicOPESingular_add_regular hRz hRzBar hRε hm hn
    {0, 1} κ B B_tilde w hW hWT hmem hR_cont hR_holo,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hcB0, hcBT0, hcB1, hcBT1]
  have he₁ : k₁ + k₂ - 1 - ((0 : ℕ) : ℤ) = k₁ + k₂ - 1 := by omega
  have he₂ : k₁ + k₂ - 1 - ((1 : ℕ) : ℤ) = k₁ + k₂ - 2 := by omega
  rw [he₁, he₂]
  simp only [pow_zero, pow_one]
  ring

/-- Unnegated radial-ordered 2D contour anticommutator at `pSet = {0, 1}` with the unique matched
structure constants $B^{0, 0} = 4, \tilde B^{0, 0} = 0, B^{1, 0} = B^{1, 1} = 0,
\tilde B^{1, 0} = \tilde B^{1, 1} = -2$, reproducing the positive-sign mode anticommutator `(4.13)`:
$2\kappa_0 \widetilde{W}_{m+n} - 2\kappa_1 (m(q_2 - 1) - n(q_1 - 1)) \doublewidetilde{W}_{m+n}$. -/
theorem fermionicModeAnticommutator_pos_zero_one_eq {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    (hB00 : B 0 0 = 4) (hBT00 : B_tilde 0 0 = 0)
    (hB10 : B 1 0 = 0) (hB11 : B 1 1 = 0)
    (hBT10 : B_tilde 1 0 = -2) (hBT11 : B_tilde 1 1 = -2)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ ({0, 1} : Finset ℕ), k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          fermionicOPESingular q₁ q₂ {0, 1} κ B B_tilde W_out W_tilde_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      2 * κ 0 * W_shifted 0 (k₁ + k₂ - 1) w -
        2 * κ 1 * (m * (q₂ - 1) - n * (q₁ - 1)) *
          W_tilde_shifted 1 (k₁ + k₂ - 2) w := by
  obtain ⟨hcB0, hcBT0, hcB1, hcBT1⟩ :=
    fermionicModeCoeff_zero_one_matched q₁ q₂ m n B B_tilde hB00 hBT00 hB10 hB11 hBT10 hBT11
  rw [twoDCommutatorRadial_pos_fermionicOPESingular_add_regular hRz hRzBar hRε hm hn
    {0, 1} κ B B_tilde w hW hWT hmem hR_cont hR_holo,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hcB0, hcBT0, hcB1, hcBT1]
  have he₁ : k₁ + k₂ - 1 - ((0 : ℕ) : ℤ) = k₁ + k₂ - 1 := by omega
  have he₂ : k₁ + k₂ - 1 - ((1 : ℕ) : ℤ) = k₁ + k₂ - 2 := by omega
  rw [he₁, he₂]
  simp only [pow_zero, pow_one]
  ring

/-- Unconditional joint-hypothesis non-vacuity witness for
`fermionicOPESingular_zero_one_eq_realization` and `fermionicModeAnticommutator_zero_one_eq` at
half-integer fermionic weights $(q_1, q_2, m, n) = (3/2, 5/2, -3/2, -1/2)$ ($k_1 = 0, k_2 = 2$),
nonzero coupling $\kappa = 2$, matched structure constants $(4, 0, 0, 0, -2, -2)$, nonzero Laurent
output currents, and nonzero regular remainder $R_{\mathrm{reg}}$, yielding both a nonzero
singular OPE `\eqref{GG-real}` (`(4.12)`) and a nonzero 2D contour anticommutator `(4.13)`. -/
theorem fermionicModeAnticommutator_zero_one_nonempty :
    ∃ (R_z R_zBar ε₂ : ℝ) (q₁ q₂ κ m n : ℂ) (k₁ k₂ : ℤ)
      (κ_fn : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
      (modeSet : ℕ → Finset ℤ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
      (W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ)
      (z zBar w wBar : ℂ) (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ),
      q₁ = 3 / 2 ∧ q₂ = 5 / 2 ∧ m = -3 / 2 ∧ n = -1 / 2 ∧
      k₁ = 0 ∧ k₂ = 2 ∧
      q₁ ≠ 1 ∧ q₂ ≠ 1 ∧ κ ≠ 0 ∧
      κ_fn 0 = κ ∧ κ_fn 1 = κ ∧
      B 0 0 = 4 ∧ B_tilde 0 0 = 0 ∧
      B 1 0 = 0 ∧ B 1 1 = 0 ∧
      B_tilde 1 0 = -2 ∧ B_tilde 1 1 = -2 ∧
      z ≠ w ∧ zBar ≠ wBar ∧ wBar ≠ 0 ∧
      DifferentiableAt ℂ (W_out 1 w) wBar ∧
      DifferentiableAt ℂ (W_tilde_out 1 w) wBar ∧
      0 < R_z ∧ 0 < R_zBar ∧ R_zBar < ε₂ ∧
      m + q₁ = (k₁ : ℂ) ∧ n + q₂ = (k₂ : ℂ) ∧
      (∀ p ∈ ({0, 1} : Finset ℕ), ∀ v ≠ 0,
        W_out p w v = ∑ r ∈ modeSet p, W_shifted p r w * v ^ (-r)) ∧
      (∀ p ∈ ({0, 1} : Finset ℕ), ∀ v ≠ 0,
        W_tilde_out p w v = ∑ r ∈ modeSet p, W_tilde_shifted p r w * v ^ (-r)) ∧
      (∀ p ∈ ({0, 1} : Finset ℕ), k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) ∧
      (∀ p ∈ ({0, 1} : Finset ℕ), ∀ v ≠ 0, W_out p w v ≠ 0 ∧ W_tilde_out p w v ≠ 0) ∧
      ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
        {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar} ∧
      (∀ uBar ∈ sphere (0 : ℂ) ε₂, ∀ u ∈ sphere uBar R_zBar,
        DifferentiableOn ℂ (fun z' ↦ R_reg z' u w uBar) (closedBall w R_z)) ∧
      (∀ z' zBar' w' wBar', R_reg z' zBar' w' wBar' ≠ 0) ∧
      fermionicOPESingular q₁ q₂ {0, 1} κ_fn B B_tilde W_out W_tilde_out z zBar w wBar ≠ 0 ∧
      twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z' zBar' w' wBar' ↦
          -(fermionicOPESingular q₁ q₂ {0, 1} κ_fn B B_tilde W_out W_tilde_out z' zBar' w' wBar') +
            R_reg z' zBar' w' wBar') w ≠ 0 := by
  let κ_fn : ℕ → ℂ := fun _ ↦ 2
  let B : ℕ → ℕ → ℂ
    | 0, 0 => 4
    | _, _ => 0
  let B_tilde : ℕ → ℕ → ℂ
    | 1, 0 => -2
    | 1, 1 => -2
    | _, _ => 0
  let modeSet : ℕ → Finset ℤ := fun p ↦ {(0 : ℤ) + 2 - 1 - (p : ℤ)}
  let W_shifted : ℕ → ℤ → ℂ → ℂ := fun _ _ _ ↦ 1
  let W_tilde_shifted : ℕ → ℤ → ℂ → ℂ := fun _ _ _ ↦ 1
  let W_out : ℕ → ℂ → ℂ → ℂ := fun p w' v ↦
    ∑ r ∈ modeSet p, W_shifted p r w' * v ^ (-r)
  let W_tilde_out : ℕ → ℂ → ℂ → ℂ := fun p w' v ↦
    ∑ r ∈ modeSet p, W_tilde_shifted p r w' * v ^ (-r)
  let R_reg : ℂ → ℂ → ℂ → ℂ → ℂ := fun _ _ _ _ ↦ 1
  have hW₁_eq : W_out 1 0 = fun _ : ℂ ↦ (1 : ℂ) := by
    funext v
    simp [W_out, modeSet, W_shifted]
  have hWT₁_eq : W_tilde_out 1 0 = fun _ : ℂ ↦ (1 : ℂ) := by
    funext v
    simp [W_tilde_out, modeSet, W_tilde_shifted]
  have hW₁ : DifferentiableAt ℂ (W_out 1 0) 1 := by
    rw [hW₁_eq]
    exact differentiableAt_const 1
  have hWT₁ : DifferentiableAt ℂ (W_tilde_out 1 0) 1 := by
    rw [hWT₁_eq]
    exact differentiableAt_const 1
  have hW : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ v ≠ 0,
      W_out p 0 v = ∑ r ∈ modeSet p, W_shifted p r 0 * v ^ (-r) := fun _ _ _ _ ↦ rfl
  have hWT : ∀ p ∈ ({0, 1} : Finset ℕ), ∀ v ≠ 0,
      W_tilde_out p 0 v = ∑ r ∈ modeSet p, W_tilde_shifted p r 0 * v ^ (-r) :=
    fun _ _ _ _ ↦ rfl
  have hmem : ∀ p ∈ ({0, 1} : Finset ℕ), (0 : ℤ) + 2 - 1 - (p : ℤ) ∈ modeSet p :=
    fun p _ ↦ Finset.mem_singleton_self _
  have hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 0 q.2.2)
      {q | q.1 ∈ sphere (0 : ℂ) 1 ∧ q.2.2 ∈ sphere (0 : ℂ) 2 ∧
        q.2.1 ∈ sphere q.2.2 1} := continuousOn_const
  have hR_holo : ∀ uBar ∈ sphere (0 : ℂ) 2, ∀ u ∈ sphere uBar 1,
      DifferentiableOn ℂ (fun z' ↦ R_reg z' u 0 uBar) (closedBall 0 1) :=
    fun _ _ _ _ ↦ differentiableOn_const 1
  have hcomm := fermionicModeAnticommutator_zero_one_eq
    (q₁ := 3 / 2) (q₂ := 5 / 2) (m := -3 / 2) (n := -1 / 2) (k₁ := 0) (k₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    κ_fn B B_tilde rfl rfl rfl rfl rfl rfl 0 hW hWT hmem hR_cont hR_holo
  refine ⟨1, 1, 2, 3 / 2, 5 / 2, 2, -3 / 2, -1 / 2, 0, 2,
    κ_fn, B, B_tilde, modeSet, W_out, W_tilde_out, W_shifted, W_tilde_shifted,
    1, 2, 0, 1, R_reg,
    rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, two_ne_zero,
    rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    one_ne_zero, by norm_num, one_ne_zero,
    hW₁, hWT₁,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    hW, hWT, hmem,
    fun p _ v hv ↦ ⟨by
        simp only [W_out, modeSet, Finset.sum_singleton, W_shifted, one_mul]
        exact zpow_ne_zero _ hv,
      by
        simp only [W_tilde_out, modeSet, Finset.sum_singleton, W_tilde_shifted, one_mul]
        exact zpow_ne_zero _ hv⟩,
    hR_cont, hR_holo, fun _ _ _ _ ↦ one_ne_zero, ?_, ?_⟩
  · rw [fermionicOPESingular_zero_one_eq_realization (3 / 2) (5 / 2) 2 κ_fn rfl rfl
      B B_tilde rfl rfl rfl rfl rfl rfl W_out W_tilde_out (by norm_num) hW₁ hWT₁,
      hWT₁_eq]
    have hW0_eval : W_out 0 0 1 = 1 := by simp [W_out, modeSet, W_shifted]
    rw [hW0_eval, deriv_const]
    norm_num
  · rw [hcomm]
    norm_num [κ_fn, W_shifted, W_tilde_shifted]

end FermionicPoleMatching

end Papers.arxiv_2306_11693
