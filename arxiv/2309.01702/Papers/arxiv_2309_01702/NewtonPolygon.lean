module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Nonlinear Moment PDEs, Formal Well-Posedness, and Moment Newton Polygons

Formalizes Section 5 of Remy–Suwińska (`arXiv:2309.01702v1`, `nonlinear_moment_PDE_V11.tex`):
* `(EQ1)` (`L593–621`): `MomentPdeTerm`, `NonlinearMomentPDE`, `pdePolyTermVal`, `pdePolyOp`,
  `evalTimeZeroPowerSeries`, `IsFormalSolution`.
* `Proposition 5.1` (`L623–644`): `momentMultinomial`, `eq_recursion`, `formalSolution`,
  `existsUnique_formalSolution`, `momentTimeCoeff_formalSolution_add`.
* `Definition 5.2` (`\label{defi:NewtonPolygon}`, `L646–653`): `quadrant`, `weightedOrder`,
  `termX`, `termY`, `momentNewtonPolygon`.
* `Assumption 5.3` (`\label{ASS1}`, `L656–658`): `SatisfiesAss1`.
* `Proposition 5.4` (`\label{GeometricStructureMomentNewtonPolygon}`, `L662–729`): `slopeTerms`,
  `edgeSlope`, `minSlope`, `momentNewtonPolygon_eq_quadrant_of_empty`,
  `momentNewtonPolygon_positive_slope_of_nonempty`, `mem_momentNewtonPolygon_slope_ineq`.
* `Definition 5.5` (`\label{DefSigmac}`, `L731–737`): `criticalValue`.
* `Proposition 5.6` (`\label{IneqMomentNewtonPolygon}`, `L741–773`): `ineq_of_ge_criticalValue`.
-/

public section

open Set

namespace Papers.arxiv_2309_01702

/-! ### Equation `(EQ1)` -/

section EquationEQ1

/-- A single monomial term `t^v * a(t, x) * ∏ ℓ, (∂_{m₀;t}^{i_ℓ} ∂_{m;x}^{q_ℓ} u)^{r_ℓ}` in
the polynomial nonlinearity `P` of `(EQ1)` (`L610–620`). -/
structure MomentPdeTerm (N κ : ℕ) (ρ₀ : ℝ) (ρ : Fin N → ℝ) where
  /-- Number of distinct moment-derivative factors `n ≥ 1` (`L615`). -/
  n : ℕ
  /-- Positivity `0 < n` (`L615`). -/
  hn : 0 < n
  /-- Time moment differentiation orders `i_ℓ < κ` (`L618`). -/
  i : Fin n → ℕ
  /-- Strict upper bound `i_ℓ < κ` (`L618`). -/
  hi : ∀ ℓ, i ℓ < κ
  /-- Spatial moment differentiation multi-indices `q_ℓ ∈ ℕ^N` (`L618`). -/
  q : Fin n → Fin N → ℕ
  /-- Factor exponents `r_ℓ ≥ 1` (`L618`). -/
  r : Fin n → ℕ
  /-- Positivity `1 ≤ r_ℓ` (`L618`). -/
  hr : ∀ ℓ, 1 ≤ r ℓ
  /-- Pairwise distinctness of the pairs `(i_ℓ, q_ℓ)` (`L618`). -/
  hiq_inj : Function.Injective (fun ℓ ↦ (i ℓ, q ℓ))
  /-- Nonnegative valuation `v` at `t = 0` (`L619`). -/
  v : ℕ
  /-- Holomorphic coefficient `a(t, x) ∈ 𝒪(D_{ρ₀,ρ₁,…,ρ_N})` (`L620`). -/
  coeff : HolomorphicPolydisc (Fin.cons ρ₀ ρ)
  /-- Non-vanishing of `a(0, x)` (`a(0, x) ≢ 0`, `L620`). -/
  coeff_t0_ne_zero : ∀ hρ₀ : 0 < ρ₀, evalTimeZero hρ₀ coeff ≠ 0

/-- Canonical unordered monomial signature `{((i_ℓ, q_ℓ), r_ℓ) : ℓ ∈ Fin n}`. -/
def MomentPdeTerm.signature {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) : Finset ((ℕ × (Fin N → ℕ)) × ℕ) :=
  Finset.univ.image fun ℓ : Fin t.n ↦ ((t.i ℓ, t.q ℓ), t.r ℓ)

/-- Definitional unfolding of `MomentPdeTerm.signature`. -/
theorem MomentPdeTerm.signature_def {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) :
    t.signature = Finset.univ.image fun ℓ : Fin t.n ↦ ((t.i ℓ, t.q ℓ), t.r ℓ) := by
  rw [MomentPdeTerm.signature]

/-- Membership characterization for `MomentPdeTerm.signature`. -/
@[simp]
theorem MomentPdeTerm.mem_signature_iff {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) (p : (ℕ × (Fin N → ℕ)) × ℕ) :
    p ∈ t.signature ↔ ∃ ℓ : Fin t.n, ((t.i ℓ, t.q ℓ), t.r ℓ) = p := by
  rw [MomentPdeTerm.signature_def, Finset.mem_image]; simp

/-- Data defining the inhomogeneous nonlinear moment PDE operator `Δ_{κ,P}` (`L593–621`). -/
structure NonlinearMomentPDE (N : ℕ) [NeZero N] where
  /-- Order `s₀ > 0` of the time moment function `m₀` (`L593`). -/
  s₀ : ℝ
  /-- Positivity `0 < s₀` (`L593`). -/
  hs₀ : 0 < s₀
  /-- Time moment function `m₀` (`L593`). -/
  m₀ : ℂ → ℂ
  /-- Regularity of `m₀` of order `s₀` (`L593`). -/
  hm₀ : IsRegularMomentFunction s₀ m₀
  /-- Spatial orders `s_1, …, s_N ≥ 1` (`L593`). -/
  s : Fin N → ℝ
  /-- Lower bound `1 ≤ s_d` (`L593`). -/
  hs : ∀ d, 1 ≤ s d
  /-- Spatial moment functions `m_1, …, m_N` (`L593`). -/
  m : Fin N → ℂ → ℂ
  /-- Regularity of each `m_d` of order `s_d` (`L593`). -/
  hm : ∀ d, IsRegularMomentFunction (s d) (m d)
  /-- Time polydisc radius `ρ₀ > 0` (`L620`). -/
  ρ₀ : ℝ
  /-- Positivity `0 < ρ₀`. -/
  hρ₀ : 0 < ρ₀
  /-- Spatial polydisc radii `ρ₁, …, ρ_N > 0` (`L597`). -/
  ρ : Fin N → ℝ
  /-- Positivity `0 < ρ_d`. -/
  hρ : ∀ d, 0 < ρ d
  /-- Order `κ ≥ 1` of the leading time moment derivative `∂_{m₀;t}^κ` (`L602`). -/
  κ : ℕ
  /-- Positivity `1 ≤ κ` (`L602`). -/
  hκ : 1 ≤ κ
  /-- Number of monomial terms in `P` (`L615–616`). -/
  numTerms : ℕ
  /-- Non-emptiness `0 < numTerms` (`L615–616`). -/
  hnumTerms : 0 < numTerms
  /-- Monomial terms forming the polynomial `P` (`L610–620`). -/
  terms : Fin numTerms → MomentPdeTerm N κ ρ₀ ρ
  /-- Distinctness of monomial signatures across terms (`L616–618`). -/
  terms_inj : Function.Injective fun k : Fin numTerms ↦ (terms k).signature

/-- Action of a single monomial term `term` in `P` on `u ∈ 𝒪(D_ρ)[[t]]` (`L611`). -/
noncomputable def pdePolyTermVal {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (term : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) : PowerSeries (HolomorphicPolydisc eq.ρ) :=
  PowerSeries.X ^ term.v * ofAnalyticSpacetime eq.hρ₀ eq.hρ term.coeff *
    ∏ ℓ : Fin term.n,
      (((momentDerivT eq.m₀) ^ (term.i ℓ))
        (powerSeriesMomentDerivMulti eq.hm eq.hρ (term.q ℓ) u)) ^ (term.r ℓ)

/-- Definitional unfolding of `pdePolyTermVal`. -/
theorem pdePolyTermVal_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (term : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    pdePolyTermVal eq term u =
      PowerSeries.X ^ term.v * ofAnalyticSpacetime eq.hρ₀ eq.hρ term.coeff *
        ∏ ℓ : Fin term.n, (((momentDerivT eq.m₀) ^ (term.i ℓ))
          (powerSeriesMomentDerivMulti eq.hm eq.hρ (term.q ℓ) u)) ^ (term.r ℓ) := by
  rw [pdePolyTermVal]

/-- Action of the polynomial nonlinearity `P(t, x, (∂_{m₀;t}^i ∂_{m;x}^q u))` on `u` (`L610`). -/
noncomputable def pdePolyOp {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) : PowerSeries (HolomorphicPolydisc eq.ρ) :=
  ∑ k : Fin eq.numTerms, pdePolyTermVal eq (eq.terms k) u

/-- Definitional unfolding of `pdePolyOp`. -/
theorem pdePolyOp_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    pdePolyOp eq u = ∑ k : Fin eq.numTerms, pdePolyTermVal eq (eq.terms k) u := by rw [pdePolyOp]

/-- Evaluation at `t = 0` of `u ∈ 𝒪(D_ρ)[[t]]`, returning `u_{0,*} / m₀(0)` (`L597`). -/
noncomputable def evalTimeZeroPowerSeries {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) : HolomorphicPolydisc ρ :=
  (((momentSeq m₀ 0)⁻¹ : ℝ) : ℂ) • momentTimeCoeff m₀ u 0

/-- Definitional unfolding of `evalTimeZeroPowerSeries`. -/
theorem evalTimeZeroPowerSeries_def {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    evalTimeZeroPowerSeries m₀ u =
      (((momentSeq m₀ 0)⁻¹ : ℝ) : ℂ) • momentTimeCoeff m₀ u 0 := by rw [evalTimeZeroPowerSeries]

/-- When `m₀` is a moment function (`m₀(0) = 1`), `evalTimeZeroPowerSeries m₀ u` equals
`PowerSeries.constantCoeff u`. -/
theorem evalTimeZeroPowerSeries_eq_constantCoeff {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ}
    {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (u : PowerSeries (HolomorphicPolydisc ρ)) :
    evalTimeZeroPowerSeries m₀ u = PowerSeries.constantCoeff u := by
  rw [evalTimeZeroPowerSeries_def, momentTimeCoeff_def, hm₀.momentSeq_zero]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-- `(∂_{m₀;t}^j u)|_{t=0}` coincides with `momentTimeCoeff m₀ u j` (`L597`, `L633`). -/
theorem evalTimeZeroPowerSeries_iterate_momentDerivT {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ}
    {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (j : ℕ)
    (u : PowerSeries (HolomorphicPolydisc ρ)) :
    evalTimeZeroPowerSeries m₀ (((momentDerivT m₀) ^ j) u) = momentTimeCoeff m₀ u j := by
  rw [evalTimeZeroPowerSeries_def, momentTimeCoeff_iterate_momentDerivT hm₀, hm₀.momentSeq_zero]
  simp

/-- Evaluation of `mkMomentSeries m₀ c` at `t = 0` recovers `c 0`. -/
theorem evalTimeZeroPowerSeries_mkMomentSeries {N : ℕ} {ρ : Fin N → ℝ} {s₀ : ℝ}
    {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀) (c : ℕ → HolomorphicPolydisc ρ) :
    evalTimeZeroPowerSeries m₀ (mkMomentSeries m₀ c) = c 0 := by
  rw [evalTimeZeroPowerSeries_def, momentTimeCoeff_mkMomentSeries hm₀, hm₀.momentSeq_zero]; simp

/-- Compatibility of `evalTimeZeroPowerSeries` with `evalTimeZero`. -/
theorem evalTimeZeroPowerSeries_ofAnalyticSpacetime {N : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (hρ₀ : 0 < ρ₀) (hρ : ∀ d, 0 < ρ d) {s₀ : ℝ} {m₀ : ℂ → ℂ}
    (hm₀ : IsMomentFunction s₀ m₀) (a : HolomorphicPolydisc (Fin.cons ρ₀ ρ)) :
    evalTimeZeroPowerSeries m₀ (ofAnalyticSpacetime hρ₀ hρ a) = evalTimeZero hρ₀ a := by
  rw [evalTimeZeroPowerSeries_eq_constantCoeff hm₀, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_ofAnalyticSpacetime, timeTaylorCoeff_zero_idx]

/-- Formal solution predicate for `(EQ1)` with data `φ` and inhomogeneity `f` (`L594–599`). -/
def IsFormalSolution {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f u : PowerSeries (HolomorphicPolydisc eq.ρ)) : Prop :=
  ((momentDerivT eq.m₀) ^ eq.κ) u - pdePolyOp eq u = f ∧
    ∀ j : Fin eq.κ, evalTimeZeroPowerSeries eq.m₀ (((momentDerivT eq.m₀) ^ j.1) u) = φ j

/-- Definitional unfolding of `IsFormalSolution`. -/
theorem isFormalSolution_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f u : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    IsFormalSolution eq φ f u ↔ ((momentDerivT eq.m₀) ^ eq.κ) u - pdePolyOp eq u = f ∧
      ∀ j : Fin eq.κ, evalTimeZeroPowerSeries eq.m₀ (((momentDerivT eq.m₀) ^ j.1) u) = φ j := by
  rw [IsFormalSolution]

end EquationEQ1

/-! ### Proposition 5.1: Formal Well-Posedness and Coefficient Recursion -/

section Proposition51

/-- The `m₀`-moment multinomial coefficient `m₀(j) / ∏ a, m₀(idx a)` (`L640`). -/
noncomputable def momentMultinomial (m₀ : ℂ → ℂ) (j : ℕ) {R : ℕ} (idx : Fin R → ℕ) : ℝ :=
  momentSeq m₀ j / ∏ a : Fin R, momentSeq m₀ (idx a)

/-- Definitional unfolding of `momentMultinomial`. -/
theorem momentMultinomial_def (m₀ : ℂ → ℂ) (j : ℕ) {R : ℕ} (idx : Fin R → ℕ) :
    momentMultinomial m₀ j idx = momentSeq m₀ j / ∏ a : Fin R, momentSeq m₀ (idx a) := by
  rw [momentMultinomial]

/-- Positivity of `momentMultinomial` for any moment function `m₀`. -/
theorem momentMultinomial_pos {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    (j : ℕ) {R : ℕ} (idx : Fin R → ℕ) : 0 < momentMultinomial m₀ j idx := by
  rw [momentMultinomial_def]
  exact div_pos (hm₀.momentSeq_pos j) (Finset.prod_pos fun a _ ↦ hm₀.momentSeq_pos (idx a))

/-- Nonvanishing of `momentMultinomial` for any moment function `m₀`. -/
theorem momentMultinomial_ne_zero {s₀ : ℝ} {m₀ : ℂ → ℂ} (hm₀ : IsMomentFunction s₀ m₀)
    (j : ℕ) {R : ℕ} (idx : Fin R → ℕ) : momentMultinomial m₀ j idx ≠ 0 :=
  (momentMultinomial_pos hm₀ j idx).ne'

/-- Total nonlinearity degree `R = ∑ ℓ, r_ℓ` of a `MomentPdeTerm`. -/
def termTotalOrder {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ} (t : MomentPdeTerm N κ ρ₀ ρ) : ℕ :=
  ∑ ℓ : Fin t.n, t.r ℓ

/-- Definitional unfolding of `termTotalOrder`. -/
theorem termTotalOrder_def {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ} (t : MomentPdeTerm N κ ρ₀ ρ) :
    termTotalOrder t = ∑ ℓ : Fin t.n, t.r ℓ := by rw [termTotalOrder]

/-- Positivity `0 < termTotalOrder t` since `0 < t.n` and `1 ≤ t.r ℓ`. -/
theorem termTotalOrder_pos {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) : 0 < termTotalOrder t := by
  rw [termTotalOrder_def]
  exact lt_of_lt_of_le (t.hr ⟨0, t.hn⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, t.hn⟩ : Fin t.n)))

/-- Factor index `ℓ ∈ Fin t.n` for flattened coordinate `a : Fin (termTotalOrder t)`. -/
def termFactorIndex {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) (a : Fin (termTotalOrder t)) : Fin t.n :=
  (finSigmaFinEquiv.symm (Fin.cast (termTotalOrder_def t) a)).1

/-- Definitional unfolding of `termFactorIndex`. -/
theorem termFactorIndex_def {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) (a : Fin (termTotalOrder t)) :
    termFactorIndex t a = (finSigmaFinEquiv.symm (Fin.cast (termTotalOrder_def t) a)).1 := by
  rw [termFactorIndex]

/-- The flattened summand `C_{i,q,r,j,n}` (`L635–637`) evaluated on a coefficient sequence `c`. -/
noncomputable def pdeRecursionSummand {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) (j : ℕ) (c : ℕ → HolomorphicPolydisc eq.ρ)
    (idx : Fin (termTotalOrder t + 1) → ℕ) : HolomorphicPolydisc eq.ρ :=
  ((momentMultinomial eq.m₀ j idx : ℝ) : ℂ) •
    (momentTimeCoeff eq.m₀ (ofAnalyticSpacetime eq.hρ₀ eq.hρ t.coeff) (idx 0) *
      ∏ a : Fin (termTotalOrder t),
        momentDerivMultiPolydisc eq.hm eq.hρ (t.q (termFactorIndex t a))
          (c (idx a.succ + t.i (termFactorIndex t a))))

/-- Definitional unfolding of `pdeRecursionSummand`. -/
theorem pdeRecursionSummand_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) (j : ℕ) (c : ℕ → HolomorphicPolydisc eq.ρ)
    (idx : Fin (termTotalOrder t + 1) → ℕ) :
    pdeRecursionSummand eq t j c idx =
      ((momentMultinomial eq.m₀ j idx : ℝ) : ℂ) •
        (momentTimeCoeff eq.m₀ (ofAnalyticSpacetime eq.hρ₀ eq.hρ t.coeff) (idx 0) *
          ∏ a : Fin (termTotalOrder t),
            momentDerivMultiPolydisc eq.hm eq.hρ (t.q (termFactorIndex t a))
              (c (idx a.succ + t.i (termFactorIndex t a)))) := by rw [pdeRecursionSummand]

/-- Antidiagonal sum over `j₀ + j₁ + … + j_R = j - t.v` for a term `t` (`L632`, `L641`). -/
noncomputable def pdeRecursionTermSum {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) (j : ℕ)
    (c : ℕ → HolomorphicPolydisc eq.ρ) : HolomorphicPolydisc eq.ρ :=
  if t.v ≤ j then
    ∑ idx ∈ Finset.finsuppAntidiag Finset.univ (j - t.v), pdeRecursionSummand eq t j c idx
  else 0

/-- Definitional unfolding of `pdeRecursionTermSum`. -/
theorem pdeRecursionTermSum_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) (j : ℕ) (c : ℕ → HolomorphicPolydisc eq.ρ) :
    pdeRecursionTermSum eq t j c =
      if t.v ≤ j then
        ∑ idx ∈ Finset.finsuppAntidiag Finset.univ (j - t.v), pdeRecursionSummand eq t j c idx
      else 0 := by rw [pdeRecursionTermSum]

/-- Vanishing of `pdeRecursionTermSum` when `j < t.v` (`L641`). -/
@[simp]
theorem pdeRecursionTermSum_of_lt {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) {j : ℕ} (hj : j < t.v)
    (c : ℕ → HolomorphicPolydisc eq.ρ) : pdeRecursionTermSum eq t j c = 0 := by
  rw [pdeRecursionTermSum_def, ite_eq_right (not_le.mpr hj)]

/-- Evaluation of `pdeRecursionTermSum` when `t.v ≤ j`. -/
theorem pdeRecursionTermSum_of_le {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) {j : ℕ} (hj : t.v ≤ j)
    (c : ℕ → HolomorphicPolydisc eq.ρ) :
    pdeRecursionTermSum eq t j c =
      ∑ idx ∈ Finset.finsuppAntidiag Finset.univ (j - t.v),
        pdeRecursionSummand eq t j c idx := by rw [pdeRecursionTermSum_def, ite_eq_left hj]

/-- Congruence for `pdeRecursionTermSum` depending only on `c n` for `n < j + eq.κ`. -/
theorem pdeRecursionTermSum_congr {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ) (j : ℕ)
    {c₁ c₂ : ℕ → HolomorphicPolydisc eq.ρ} (hc : ∀ n < j + eq.κ, c₁ n = c₂ n) :
    pdeRecursionTermSum eq t j c₁ = pdeRecursionTermSum eq t j c₂ := by
  by_cases hj : t.v ≤ j
  · rw [pdeRecursionTermSum_of_le eq t hj, pdeRecursionTermSum_of_le eq t hj]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [pdeRecursionSummand_def, pdeRecursionSummand_def]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun a _ ↦ congrArg _ (hc _ ?_)))
    have hle : idx a.succ ≤ j - t.v := (Finset.mem_finsuppAntidiag.mp hidx).1 ▸
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a.succ)
    have hi := t.hi (termFactorIndex t a); omega
  · rw [pdeRecursionTermSum_of_lt eq t (not_le.mp hj),
      pdeRecursionTermSum_of_lt eq t (not_le.mp hj)]

private lemma coeff_eq_inv_smul_momentTimeCoeff {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (p : PowerSeries (HolomorphicPolydisc eq.ρ)) (h : ℕ) :
    PowerSeries.coeff h p = (((momentSeq eq.m₀ h)⁻¹ : ℝ) : ℂ) • momentTimeCoeff eq.m₀ p h := by
  rw [momentTimeCoeff_def, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (eq.hm₀.isMoment.momentSeq_ne_zero h), Complex.ofReal_one, one_smul]

private lemma momentTimeCoeff_iterate_momentDerivT_spatial {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (q : Fin N → ℕ) (i h : ℕ)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    momentTimeCoeff eq.m₀
      (((momentDerivT eq.m₀) ^ i) (powerSeriesMomentDerivMulti eq.hm eq.hρ q u)) h =
      momentDerivMultiPolydisc eq.hm eq.hρ q (momentTimeCoeff eq.m₀ u (h + i)) := by
  rw [momentTimeCoeff_iterate_momentDerivT eq.hm₀.isMoment, momentTimeCoeff_def,
    coeff_powerSeriesMomentDerivMulti, ← map_smul, ← momentTimeCoeff_def]

private lemma prod_pow_eq_termFactor {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    {M : Type*} [CommMonoid M] (t : MomentPdeTerm N κ ρ₀ ρ) (f : Fin t.n → M) :
    (∏ ℓ : Fin t.n, f ℓ ^ t.r ℓ) = ∏ a : Fin (termTotalOrder t), f (termFactorIndex t a) := by
  have h1 : (∏ ℓ : Fin t.n, f ℓ ^ t.r ℓ) = ∏ p : (ℓ : Fin t.n) × Fin (t.r ℓ), f p.1 := by
    rw [Fintype.prod_sigma (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)]
    exact Finset.prod_congr rfl fun ℓ _ ↦ by
      dsimp only; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 := Fintype.prod_equiv finSigmaFinEquiv (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)
    (fun a ↦ f (finSigmaFinEquiv.symm a).1) fun p ↦ by rw [Equiv.symm_apply_apply]
  exact h1.trans (h2.trans (Fintype.prod_equiv (finCongr (termTotalOrder_def t).symm) _ _
    fun a ↦ by rw [termFactorIndex_def]; rfl))

private lemma prod_smul_eq {ι M : Type*} [CommRing M] [Algebra ℂ M]
    (s : Finset ι) (c : ι → ℂ) (g : ι → M) :
    (∏ i ∈ s, c i • g i) = (∏ i ∈ s, c i) • ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih, smul_mul_smul_comm]

/-- Exact moment-coefficient formula for a single monomial term `pdePolyTermVal eq t u`. -/
theorem momentTimeCoeff_pdePolyTermVal {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (t : MomentPdeTerm N eq.κ eq.ρ₀ eq.ρ)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    momentTimeCoeff eq.m₀ (pdePolyTermVal eq t u) j =
      pdeRecursionTermSum eq t j (momentTimeCoeff eq.m₀ u) := by
  let A := ofAnalyticSpacetime eq.hρ₀ eq.hρ t.coeff
  let W : Fin t.n → PowerSeries (HolomorphicPolydisc eq.ρ) := fun ℓ ↦
    ((momentDerivT eq.m₀) ^ (t.i ℓ)) (powerSeriesMomentDerivMulti eq.hm eq.hρ (t.q ℓ) u)
  let factors : Fin (termTotalOrder t + 1) → PowerSeries (HolomorphicPolydisc eq.ρ) :=
    Fin.cons A (fun a : Fin (termTotalOrder t) ↦ W (termFactorIndex t a))
  have hterm : pdePolyTermVal eq t u =
      PowerSeries.X ^ t.v * ∏ i : Fin (termTotalOrder t + 1), factors i := by
    rw [pdePolyTermVal_def, mul_assoc, Fin.prod_univ_succ]
    simp only [factors, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (PowerSeries.X ^ t.v * ·) (congrArg (A * ·) (prod_pow_eq_termFactor t W))
  by_cases hj : t.v ≤ j
  · rw [pdeRecursionTermSum_of_le eq t hj, momentTimeCoeff_def, hterm]
    rw [show PowerSeries.coeff j (PowerSeries.X ^ t.v * ∏ i, factors i) =
        PowerSeries.coeff (j - t.v) (∏ i, factors i) from by
      conv_lhs => rw [← Nat.sub_add_cancel hj]; exact PowerSeries.coeff_X_pow_mul _ _ _]
    rw [PowerSeries.coeff_prod, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Fin.prod_univ_succ]; simp only [factors, Fin.cons_zero, Fin.cons_succ]
    rw [coeff_eq_inv_smul_momentTimeCoeff eq A (idx 0)]
    have hW_prod : (∏ a : Fin (termTotalOrder t),
        PowerSeries.coeff (idx a.succ) (W (termFactorIndex t a))) =
        (∏ a : Fin (termTotalOrder t), (((momentSeq eq.m₀ (idx a.succ))⁻¹ : ℝ) : ℂ)) •
          ∏ a : Fin (termTotalOrder t), momentDerivMultiPolydisc eq.hm eq.hρ
            (t.q (termFactorIndex t a))
            (momentTimeCoeff eq.m₀ u (idx a.succ + t.i (termFactorIndex t a))) := by
      rw [← prod_smul_eq Finset.univ]
      exact Finset.prod_congr rfl fun a _ ↦ by
        rw [coeff_eq_inv_smul_momentTimeCoeff eq (W (termFactorIndex t a)) (idx a.succ),
          momentTimeCoeff_iterate_momentDerivT_spatial eq _ _ _ u]
    rw [hW_prod, smul_mul_smul_comm, smul_smul, pdeRecursionSummand_def, momentMultinomial_def]
    congr 1
    rw [show (∏ a : Fin (termTotalOrder t), (((momentSeq eq.m₀ (idx a.succ))⁻¹ : ℝ) : ℂ)) =
        (((∏ a : Fin (termTotalOrder t), (momentSeq eq.m₀ (idx a.succ))⁻¹ : ℝ) : ℂ)) from
      by push_cast; rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; rw [Fin.prod_univ_succ, div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib]
  · rw [pdeRecursionTermSum_of_lt eq t (not_le.mp hj), momentTimeCoeff_def, hterm,
      PowerSeries.coeff_X_pow_mul', ite_eq_right hj, smul_zero]

/-- Exact moment-coefficient formula for `pdePolyOp eq u`. -/
theorem momentTimeCoeff_pdePolyOp {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (u : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    momentTimeCoeff eq.m₀ (pdePolyOp eq u) j =
      ∑ k : Fin eq.numTerms, pdeRecursionTermSum eq (eq.terms k) j (momentTimeCoeff eq.m₀ u) := by
  rw [pdePolyOp_def, momentTimeCoeff_def, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← momentTimeCoeff_def]; exact momentTimeCoeff_pdePolyTermVal eq (eq.terms k) u j

private lemma momentTimeCoeff_sub {N : ℕ} {ρ : Fin N → ℝ} (m₀ : ℂ → ℂ)
    (u v : PowerSeries (HolomorphicPolydisc ρ)) (j : ℕ) :
    momentTimeCoeff m₀ (u - v) j = momentTimeCoeff m₀ u j - momentTimeCoeff m₀ v j := by
  rw [momentTimeCoeff_def, momentTimeCoeff_def, momentTimeCoeff_def, map_sub, smul_sub]

/-- Characterization of `IsFormalSolution` by the initial conditions and recursion (`L632–637`). -/
theorem isFormalSolution_iff_recursion {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f u : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    IsFormalSolution eq φ f u ↔
      (∀ j : Fin eq.κ, momentTimeCoeff eq.m₀ u j.1 = φ j) ∧
        ∀ j : ℕ,
          momentTimeCoeff eq.m₀ u (j + eq.κ) =
            momentTimeCoeff eq.m₀ f j +
              ∑ k : Fin eq.numTerms,
                pdeRecursionTermSum eq (eq.terms k) j (momentTimeCoeff eq.m₀ u) := by
  rw [isFormalSolution_def, and_comm]
  refine and_congr (forall_congr' fun j ↦ ?_) ⟨fun hpde j ↦ ?_, fun hrec ↦ ?_⟩
  · rw [evalTimeZeroPowerSeries_iterate_momentDerivT eq.hm₀.isMoment]
  · have hmc := congrArg (fun p ↦ momentTimeCoeff eq.m₀ p j) hpde
    rw [momentTimeCoeff_sub, momentTimeCoeff_iterate_momentDerivT eq.hm₀.isMoment,
      momentTimeCoeff_pdePolyOp] at hmc
    exact eq_add_of_sub_eq hmc
  · rw [← mkMomentSeries_momentTimeCoeff eq.hm₀.isMoment
        (((momentDerivT eq.m₀) ^ eq.κ) u - pdePolyOp eq u),
      ← mkMomentSeries_momentTimeCoeff eq.hm₀.isMoment f]
    exact congrArg (mkMomentSeries eq.m₀) (funext fun j ↦ by
      rw [momentTimeCoeff_sub, momentTimeCoeff_iterate_momentDerivT eq.hm₀.isMoment,
        momentTimeCoeff_pdePolyOp, hrec j, add_sub_cancel_right])

/-- **Proposition 5.1 (recursion formula, `L632–637`)**: any formal solution `u` of `(EQ1)`
satisfies the moment-coefficient recursion at `j + eq.κ`. -/
theorem eq_recursion {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hu : IsFormalSolution eq φ f u) (j : ℕ) :
    momentTimeCoeff eq.m₀ u (j + eq.κ) =
      momentTimeCoeff eq.m₀ f j +
        ∑ k : Fin eq.numTerms, pdeRecursionTermSum eq (eq.terms k) j (momentTimeCoeff eq.m₀ u) :=
  ((isFormalSolution_iff_recursion eq φ f u).mp hu).2 j

private noncomputable def formalSolutionCoeffAux {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (m : ℕ)
    (rec : ∀ n, Nat.lt_wfRel.rel n m → HolomorphicPolydisc eq.ρ) : HolomorphicPolydisc eq.ρ :=
  if hm : m < eq.κ then φ ⟨m, hm⟩
  else momentTimeCoeff eq.m₀ f (m - eq.κ) + ∑ k : Fin eq.numTerms,
    pdeRecursionTermSum eq (eq.terms k) (m - eq.κ) fun n ↦ if hn : n < m then rec n hn else 0

/-- Unique sequence of moment coefficients `u_{j,*}` determined inductively (`L631–637`). -/
noncomputable def formalSolutionCoeff {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) : ℕ → HolomorphicPolydisc eq.ρ :=
  WellFounded.fix Nat.lt_wfRel.wf (formalSolutionCoeffAux eq φ f)

/-- Initial values `u_{j,*} = φ_j` for `j < eq.κ` (`L633`). -/
theorem formalSolutionCoeff_lt {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) {j : ℕ} (hj : j < eq.κ) :
    formalSolutionCoeff eq φ f j = φ ⟨j, hj⟩ := by
  rw [formalSolutionCoeff, WellFounded.fix_eq]; exact dite_eq_left hj

/-- Recursive step for `u_{j + κ, *}` (`L632`). -/
theorem formalSolutionCoeff_add {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    formalSolutionCoeff eq φ f (j + eq.κ) =
      momentTimeCoeff eq.m₀ f j +
        ∑ k : Fin eq.numTerms,
          pdeRecursionTermSum eq (eq.terms k) j (formalSolutionCoeff eq φ f) := by
  conv_lhs => rw [formalSolutionCoeff, WellFounded.fix_eq]
  dsimp only [formalSolutionCoeffAux]
  rw [dite_eq_right (by omega : ¬ j + eq.κ < eq.κ), Nat.add_sub_cancel]
  exact congrArg (momentTimeCoeff eq.m₀ f j + ·) (Finset.sum_congr rfl fun k _ ↦
    pdeRecursionTermSum_congr eq (eq.terms k) j fun n hn ↦ by
      rw [dite_eq_left hn, formalSolutionCoeff])

/-- The unique formal power series solution `ũ(t, x) = ∑ u_{j,*} t^j / m₀(j)` of `(EQ1)`
(`Proposition 5.1`, `L623–644`). -/
noncomputable def formalSolution {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) : PowerSeries (HolomorphicPolydisc eq.ρ) :=
  mkMomentSeries eq.m₀ (formalSolutionCoeff eq φ f)

/-- Definitional unfolding of `formalSolution`. -/
theorem formalSolution_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    formalSolution eq φ f =
      mkMomentSeries eq.m₀ (formalSolutionCoeff eq φ f) := by rw [formalSolution]

/-- Moment coefficients of `formalSolution eq φ f`. -/
@[simp]
theorem momentTimeCoeff_formalSolution {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    momentTimeCoeff eq.m₀ (formalSolution eq φ f) j = formalSolutionCoeff eq φ f j := by
  rw [formalSolution_def, momentTimeCoeff_mkMomentSeries eq.hm₀.isMoment]

/-- Initial moment coefficients of `formalSolution eq φ f` for `j < eq.κ` (`L633`). -/
theorem momentTimeCoeff_formalSolution_lt {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : Fin eq.κ) :
    momentTimeCoeff eq.m₀ (formalSolution eq φ f) j.1 = φ j := by
  rw [momentTimeCoeff_formalSolution, formalSolutionCoeff_lt eq φ f j.2]

/-- Recursion formula satisfied by `momentTimeCoeff eq.m₀ (formalSolution eq φ f)` (`L632`). -/
theorem momentTimeCoeff_formalSolution_add {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
    (f : PowerSeries (HolomorphicPolydisc eq.ρ)) (j : ℕ) :
    momentTimeCoeff eq.m₀ (formalSolution eq φ f) (j + eq.κ) =
      momentTimeCoeff eq.m₀ f j +
        ∑ k : Fin eq.numTerms,
          pdeRecursionTermSum eq (eq.terms k) j
            (momentTimeCoeff eq.m₀ (formalSolution eq φ f)) := by
  rw [show momentTimeCoeff eq.m₀ (formalSolution eq φ f) = formalSolutionCoeff eq φ f from
    funext (momentTimeCoeff_formalSolution eq φ f)]
  exact formalSolutionCoeff_add eq φ f j

/-- `formalSolution eq φ f` is a formal solution of `(EQ1)`. -/
theorem formalSolution_isFormalSolution {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    IsFormalSolution eq φ f (formalSolution eq φ f) :=
  (isFormalSolution_iff_recursion eq φ f (formalSolution eq φ f)).mpr
    ⟨momentTimeCoeff_formalSolution_lt eq φ f, momentTimeCoeff_formalSolution_add eq φ f⟩

/-- **Proposition 5.1 (`L623–644`)**: Eq. `(EQ1)` is formally well-posed — for any `φ` and `f`,
there exists a unique formal power series solution `u ∈ 𝒪(D_ρ)[[t]]`. -/
theorem existsUnique_formalSolution {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f : PowerSeries (HolomorphicPolydisc eq.ρ)) :
    ∃! u : PowerSeries (HolomorphicPolydisc eq.ρ), IsFormalSolution eq φ f u := by
  refine ⟨formalSolution eq φ f, formalSolution_isFormalSolution eq φ f, fun u hu ↦ ?_⟩
  have hrec := (isFormalSolution_iff_recursion eq φ f u).mp hu
  have hcoeff : ∀ m : ℕ,
      momentTimeCoeff eq.m₀ u m = momentTimeCoeff eq.m₀ (formalSolution eq φ f) m := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < eq.κ
      · exact (hrec.1 ⟨m, hm⟩).trans (momentTimeCoeff_formalSolution_lt eq φ f ⟨m, hm⟩).symm
      · have hj : (m - eq.κ) + eq.κ = m := Nat.sub_add_cancel (not_lt.mp hm)
        rw [← hj, hrec.2 (m - eq.κ), momentTimeCoeff_formalSolution_add]
        exact congrArg (momentTimeCoeff eq.m₀ f (m - eq.κ) + ·) (Finset.sum_congr rfl fun k _ ↦
          pdeRecursionTermSum_congr eq (eq.terms k) (m - eq.κ) fun n hn ↦ ih n (hj ▸ hn))
  rw [← mkMomentSeries_momentTimeCoeff eq.hm₀.isMoment u,
    ← mkMomentSeries_momentTimeCoeff eq.hm₀.isMoment (formalSolution eq φ f)]
  exact congrArg (mkMomentSeries eq.m₀) (funext hcoeff)

end Proposition51

/-! ### Definition 5.2, Assumption `ASS1`, and Proposition 5.4: Moment Newton Polygon -/

section NewtonPolygonGeom

/-- Upper-left quadrant `C(a, b) = {(x, y) ∈ ℝ² | x ≤ a ∧ b ≤ y}` (`L646`). -/
def quadrant (a b : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ a ∧ b ≤ p.2}

/-- Definitional unfolding of `quadrant`. -/
theorem quadrant_def (a b : ℝ) : quadrant a b = {p : ℝ × ℝ | p.1 ≤ a ∧ b ≤ p.2} := by rw [quadrant]

/-- Membership characterization for `quadrant a b`. -/
@[simp, grind =]
theorem mem_quadrant_iff {a b : ℝ} {p : ℝ × ℝ} : p ∈ quadrant a b ↔ p.1 ≤ a ∧ b ≤ p.2 := by
  rw [quadrant_def]; rfl

/-- Every quadrant `C(a, b)` is convex in `ℝ × ℝ`. -/
theorem convex_quadrant (a b : ℝ) : Convex ℝ (quadrant a b) := by
  have hEq : quadrant a b =
      {p : ℝ × ℝ | LinearMap.fst ℝ ℝ ℝ p ≤ a} ∩ {p : ℝ × ℝ | b ≤ LinearMap.snd ℝ ℝ ℝ p} := by
    ext p; simp
  exact hEq ▸ (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear a).inter
    (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear b)

/-- Inclusion between quadrants: `C(a₁, b₁) ⊆ C(a₂, b₂)` when `a₁ ≤ a₂` and `b₂ ≤ b₁`. -/
theorem quadrant_subset_quadrant {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    quadrant a₁ b₁ ⊆ quadrant a₂ b₂ := fun _ hp ↦
  mem_quadrant_iff.mpr ⟨(mem_quadrant_iff.mp hp).1.trans ha, hb.trans (mem_quadrant_iff.mp hp).2⟩

/-- Weighted multi-index order `λ(s q) = ∑ d, s_d q_d` (`L652`). -/
def weightedOrder {N : ℕ} (s : Fin N → ℝ) (q : Fin N → ℕ) : ℝ := ∑ d : Fin N, s d * (q d : ℝ)

/-- Definitional unfolding of `weightedOrder`. -/
theorem weightedOrder_def {N : ℕ} (s : Fin N → ℝ) (q : Fin N → ℕ) :
    weightedOrder s q = ∑ d : Fin N, s d * (q d : ℝ) := by rw [weightedOrder]

/-- Nonnegativity of `weightedOrder s q` when `0 ≤ s d` for all `d`. -/
theorem weightedOrder_nonneg {N : ℕ} {s : Fin N → ℝ} (hs : ∀ d, 0 ≤ s d) (q : Fin N → ℕ) :
    0 ≤ weightedOrder s q := by
  rw [weightedOrder_def]; exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hs d) (Nat.cast_nonneg _)

/-- Horizontal corner coordinate `∑ ℓ, (s₀ r_ℓ i_ℓ + r_ℓ λ(s q_ℓ))` of term `k` (`L650`). -/
def termX {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (k : Fin eq.numTerms) : ℝ :=
  let t := eq.terms k
  ∑ ℓ : Fin t.n, (eq.s₀ * (t.r ℓ : ℝ) * (t.i ℓ : ℝ) + (t.r ℓ : ℝ) * weightedOrder eq.s (t.q ℓ))

/-- Definitional unfolding of `termX`. -/
theorem termX_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (k : Fin eq.numTerms) :
    termX eq k = ∑ ℓ : Fin (eq.terms k).n,
      (eq.s₀ * ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ) +
        ((eq.terms k).r ℓ : ℝ) * weightedOrder eq.s ((eq.terms k).q ℓ)) := by rw [termX]

/-- Nonnegativity of `termX eq k`. -/
theorem termX_nonneg {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (k : Fin eq.numTerms) :
    0 ≤ termX eq k := by
  rw [termX_def]
  exact Finset.sum_nonneg fun ℓ _ ↦ add_nonneg
    (mul_nonneg (mul_nonneg eq.hs₀.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (weightedOrder_nonneg (fun d ↦ by linarith [eq.hs d]) _))

/-- Vertical corner coordinate `v - ∑ ℓ, r_ℓ i_ℓ` of a `MomentPdeTerm` (`L650`). -/
def termY {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ} (t : MomentPdeTerm N κ ρ₀ ρ) : ℝ :=
  (t.v : ℝ) - ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ)

/-- Definitional unfolding of `termY`. -/
theorem termY_def {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ} (t : MomentPdeTerm N κ ρ₀ ρ) :
    termY t = (t.v : ℝ) - ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ) := by rw [termY]

/-- **Definition 5.2 (`\label{defi:NewtonPolygon}`, `L648–653`)**: The moment Newton polygon
`𝒩(Δ_{κ,P})` associated with `(EQ1)`. -/
def momentNewtonPolygon {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (quadrant (eq.s₀ * (eq.κ : ℝ)) (-(eq.κ : ℝ)) ∪
      ⋃ k : Fin eq.numTerms, quadrant (termX eq k) (termY (eq.terms k)))

/-- Definitional unfolding of `momentNewtonPolygon`. -/
theorem momentNewtonPolygon_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    momentNewtonPolygon eq = convexHull ℝ (quadrant (eq.s₀ * (eq.κ : ℝ)) (-(eq.κ : ℝ)) ∪
      ⋃ k : Fin eq.numTerms, quadrant (termX eq k) (termY (eq.terms k))) := by
  rw [momentNewtonPolygon]

/-- Convexity of `momentNewtonPolygon eq`. -/
theorem convex_momentNewtonPolygon {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    Convex ℝ (momentNewtonPolygon eq) := by
  rw [momentNewtonPolygon_def]; exact convex_convexHull ℝ _

/-- The principal quadrant `C(s₀ κ, -κ)` lies inside `momentNewtonPolygon eq`. -/
theorem quadrant_subset_momentNewtonPolygon {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    quadrant (eq.s₀ * (eq.κ : ℝ)) (-(eq.κ : ℝ)) ⊆ momentNewtonPolygon eq := fun _ hp ↦ by
  rw [momentNewtonPolygon_def]; exact subset_convexHull ℝ _ (Set.mem_union_left _ hp)

/-- Each term quadrant `C(termX eq k, termY (eq.terms k))` lies inside `momentNewtonPolygon eq`. -/
theorem term_quadrant_subset_momentNewtonPolygon {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (k : Fin eq.numTerms) :
    quadrant (termX eq k) (termY (eq.terms k)) ⊆ momentNewtonPolygon eq := fun _ hp ↦ by
  rw [momentNewtonPolygon_def]
  exact subset_convexHull ℝ _ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k, hp⟩))

/-- The principal corner `(s₀ κ, -κ)` belongs to `momentNewtonPolygon eq`. -/
theorem point_mem_momentNewtonPolygon {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    (eq.s₀ * (eq.κ : ℝ), -(eq.κ : ℝ)) ∈ momentNewtonPolygon eq :=
  quadrant_subset_momentNewtonPolygon eq (mem_quadrant_iff.mpr ⟨le_rfl, le_rfl⟩)

/-- Every term corner `(termX eq k, termY (eq.terms k))` belongs to `momentNewtonPolygon eq`. -/
theorem term_point_mem_momentNewtonPolygon {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : (termX eq k, termY (eq.terms k)) ∈ momentNewtonPolygon eq :=
  term_quadrant_subset_momentNewtonPolygon eq k (mem_quadrant_iff.mpr ⟨le_rfl, le_rfl⟩)

/-- **Assumption 5.3 (`\label{ASS1}`, `L656–658`)**: `∑ ℓ, r_ℓ i_ℓ - v < κ` for every monomial
term in `P`. -/
def SatisfiesAss1 {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) : Prop :=
  ∀ k : Fin eq.numTerms,
    ∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ < eq.κ + (eq.terms k).v

/-- Definitional unfolding of `SatisfiesAss1`. -/
theorem satisfiesAss1_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    SatisfiesAss1 eq ↔ ∀ k : Fin eq.numTerms,
      ∑ ℓ : Fin (eq.terms k).n, (eq.terms k).r ℓ * (eq.terms k).i ℓ < eq.κ + (eq.terms k).v := by
  rw [SatisfiesAss1]

/-- Under `SatisfiesAss1 eq`, `0 < κ + termY (eq.terms k)` for every term `k`. -/
theorem SatisfiesAss1.add_termY_pos {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) (k : Fin eq.numTerms) : 0 < (eq.κ : ℝ) + termY (eq.terms k) := by
  rw [termY_def]
  have hreal : (∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ)) <
      (eq.κ : ℝ) + ((eq.terms k).v : ℝ) := by exact_mod_cast hAss1 k
  linarith

private lemma neg_kappa_le_termY_of_termX_le {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {k : Fin eq.numTerms} (hx : termX eq k ≤ eq.s₀ * (eq.κ : ℝ)) :
    -(eq.κ : ℝ) ≤ termY (eq.terms k) := by
  rw [termX_def] at hx; rw [termY_def]
  have hq_nn : 0 ≤ ∑ ℓ : Fin (eq.terms k).n,
      ((eq.terms k).r ℓ : ℝ) * weightedOrder eq.s ((eq.terms k).q ℓ) :=
    Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (weightedOrder_nonneg (fun d ↦ by linarith [eq.hs d]) _)
  simp only [Finset.sum_add_distrib] at hx
  have hmul : eq.s₀ * (∑ ℓ : Fin (eq.terms k).n,
      ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ)) ≤ eq.s₀ * (eq.κ : ℝ) := by
    simp only [Finset.mul_sum, ← mul_assoc]; linarith
  have hri := le_of_mul_le_mul_left hmul eq.hs₀
  linarith [Nat.cast_nonneg (α := ℝ) (eq.terms k).v]

/-- The set `𝒮` of term indices satisfying `s₀ κ < termX eq k` (`L663–665`). -/
noncomputable def slopeTerms {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    Finset (Fin eq.numTerms) := Finset.univ.filter fun k ↦ eq.s₀ * (eq.κ : ℝ) < termX eq k

/-- Definitional unfolding of `slopeTerms`. -/
theorem slopeTerms_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    slopeTerms eq =
      Finset.univ.filter fun k ↦ eq.s₀ * (eq.κ : ℝ) < termX eq k := by rw [slopeTerms]

/-- Membership characterization for `slopeTerms eq`. -/
@[simp]
theorem mem_slopeTerms_iff {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : k ∈ slopeTerms eq ↔ eq.s₀ * (eq.κ : ℝ) < termX eq k := by
  rw [slopeTerms_def, Finset.mem_filter]; simp

/-- Slope of the segment from `(s₀ κ, -κ)` to `(termX eq k, termY (eq.terms k))` (`L670`). -/
noncomputable def edgeSlope {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : ℝ :=
  ((eq.κ : ℝ) + termY (eq.terms k)) / (termX eq k - eq.s₀ * (eq.κ : ℝ))

/-- Definitional unfolding of `edgeSlope`. -/
theorem edgeSlope_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (k : Fin eq.numTerms) :
    edgeSlope eq k =
      ((eq.κ : ℝ) + termY (eq.terms k)) / (termX eq k - eq.s₀ * (eq.κ : ℝ)) := by rw [edgeSlope]

/-- Strict positivity of `edgeSlope eq k` for `k ∈ slopeTerms eq` under `SatisfiesAss1 eq`. -/
theorem edgeSlope_pos {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {k : Fin eq.numTerms} (hk : k ∈ slopeTerms eq) :
    0 < edgeSlope eq k := by
  rw [edgeSlope_def]
  exact div_pos (hAss1.add_termY_pos k) (sub_pos.mpr ((mem_slopeTerms_iff eq k).mp hk))

/-- Minimal positive slope `k = min_{k' ∈ 𝒮} edgeSlope eq k'` (`L670`). -/
noncomputable def minSlope {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : (slopeTerms eq).Nonempty) : ℝ := (slopeTerms eq).inf' hS (edgeSlope eq)

/-- Definitional unfolding of `minSlope`. -/
theorem minSlope_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : (slopeTerms eq).Nonempty) :
    minSlope eq hS = (slopeTerms eq).inf' hS (edgeSlope eq) := by rw [minSlope]

/-- `minSlope eq hS` is at most `edgeSlope eq k` for every `k ∈ slopeTerms eq`. -/
theorem minSlope_le {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : (slopeTerms eq).Nonempty) {k : Fin eq.numTerms} (hk : k ∈ slopeTerms eq) :
    minSlope eq hS ≤ edgeSlope eq k := by rw [minSlope_def]; exact Finset.inf'_le (edgeSlope eq) hk

/-- Existence of a minimizing term `k* ∈ slopeTerms eq` attaining `minSlope eq hS` (`L672`). -/
theorem exists_mem_slopeTerms_eq_minSlope {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : (slopeTerms eq).Nonempty) :
    ∃ k_star ∈ slopeTerms eq, minSlope eq hS = edgeSlope eq k_star := by
  rw [minSlope_def]; exact Finset.exists_mem_eq_inf' hS (edgeSlope eq)

/-- Strict positivity `0 < minSlope eq hS` under `SatisfiesAss1 eq`. -/
theorem minSlope_pos {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty) : 0 < minSlope eq hS := by
  obtain ⟨k_star, hk, heq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
  rw [heq]; exact edgeSlope_pos hAss1 hk

/-- **Proposition 5.4(1) (`L667`, `L723–725`, Fig. 1(a))**: when `𝒮 = ∅`, the moment Newton
polygon collapses to the quadrant `C(s₀ κ, -κ)`. -/
theorem momentNewtonPolygon_eq_quadrant_of_empty {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (hS : slopeTerms eq = ∅) :
    momentNewtonPolygon eq = quadrant (eq.s₀ * (eq.κ : ℝ)) (-(eq.κ : ℝ)) := by
  refine Subset.antisymm ?_ (quadrant_subset_momentNewtonPolygon eq)
  rw [momentNewtonPolygon_def]
  refine convexHull_min (Set.union_subset Subset.rfl (Set.iUnion_subset fun k ↦ ?_))
    (convex_quadrant _ _)
  have hk_not : termX eq k ≤ eq.s₀ * (eq.κ : ℝ) := by
    rw [← not_lt, ← mem_slopeTerms_iff eq k, hS]; simp
  exact quadrant_subset_quadrant hk_not (neg_kappa_le_termY_of_termX_le hk_not)

/-- When `𝒮 = ∅`, no point in `momentNewtonPolygon eq` lies strictly to the right of `s₀ κ`,
and any point with `p.1 < s₀ κ` has non-positive slope from `(s₀ κ, -κ)` (`L667`). -/
theorem momentNewtonPolygon_no_positive_slope_of_empty {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (hS : slopeTerms eq = ∅) :
    (∀ p ∈ momentNewtonPolygon eq, p.1 ≤ eq.s₀ * (eq.κ : ℝ) ∧ -(eq.κ : ℝ) ≤ p.2) ∧
      (∀ p ∈ momentNewtonPolygon eq, p.1 < eq.s₀ * (eq.κ : ℝ) →
        (p.2 - (-(eq.κ : ℝ))) / (p.1 - eq.s₀ * (eq.κ : ℝ)) ≤ 0) := by
  have hmem : ∀ p ∈ momentNewtonPolygon eq,
      p.1 ≤ eq.s₀ * (eq.κ : ℝ) ∧ -(eq.κ : ℝ) ≤ p.2 := fun p hp ↦ by
    rwa [momentNewtonPolygon_eq_quadrant_of_empty eq hS, mem_quadrant_iff] at hp
  exact ⟨hmem, fun p hp hlt ↦
    div_nonpos_of_nonneg_of_nonpos (by linarith [(hmem p hp).2]) (by linarith)⟩

/-- Every point `(x, y) ∈ 𝒩(Δ_{κ,P})` lies in the bounding half-plane
`minSlope eq hS * (x - s₀ κ) ≤ y + κ` (`L668–672`). -/
theorem mem_momentNewtonPolygon_slope_ineq {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq)
    (hS : (slopeTerms eq).Nonempty) {p : ℝ × ℝ} (hp : p ∈ momentNewtonPolygon eq) :
    minSlope eq hS * (p.1 - eq.s₀ * (eq.κ : ℝ)) ≤ p.2 + (eq.κ : ℝ) := by
  let m := minSlope eq hS
  have hm_pos : 0 < m := minSlope_pos hAss1 hS
  let H : Set (ℝ × ℝ) := {q : ℝ × ℝ | m * (q.1 - eq.s₀ * (eq.κ : ℝ)) ≤ q.2 + (eq.κ : ℝ)}
  let f : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - m • LinearMap.fst ℝ ℝ ℝ
  have hHeq : H = {q : ℝ × ℝ | -(m * (eq.s₀ * (eq.κ : ℝ))) - (eq.κ : ℝ) ≤ f q} := by
    ext q
    change m * (q.1 - eq.s₀ * (eq.κ : ℝ)) ≤ q.2 + (eq.κ : ℝ) ↔
      -(m * (eq.s₀ * (eq.κ : ℝ))) - (eq.κ : ℝ) ≤ f q
    simp only [f, LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, smul_eq_mul]
    rw [mul_sub]; constructor <;> intro h <;> linarith
  have hQ0 : quadrant (eq.s₀ * (eq.κ : ℝ)) (-(eq.κ : ℝ)) ⊆ H := fun q hq ↦ by
    rw [mem_quadrant_iff] at hq
    have := mul_nonpos_of_nonneg_of_nonpos hm_pos.le (sub_nonpos.mpr hq.1)
    change m * (q.1 - eq.s₀ * (eq.κ : ℝ)) ≤ q.2 + (eq.κ : ℝ); linarith [hq.2]
  refine (convexHull_min (Set.union_subset hQ0 (Set.iUnion_subset fun k ↦ ?_))
    (hHeq ▸ convex_halfSpace_ge f.isLinear _)) (momentNewtonPolygon_def eq ▸ hp)
  by_cases hk : k ∈ slopeTerms eq
  · intro q hq; rw [mem_quadrant_iff] at hq
    have hm_le := minSlope_le eq hS hk; rw [edgeSlope_def] at hm_le
    have hm_mul := (le_div_iff₀ (sub_pos.mpr ((mem_slopeTerms_iff eq k).mp hk))).mp hm_le
    have hq_mul :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hq.1 (eq.s₀ * (eq.κ : ℝ))) hm_pos.le
    change m * (q.1 - eq.s₀ * (eq.κ : ℝ)) ≤ q.2 + (eq.κ : ℝ); linarith [hq.2]
  · have hk_le : termX eq k ≤ eq.s₀ * (eq.κ : ℝ) := by rwa [mem_slopeTerms_iff, not_lt] at hk
    exact (quadrant_subset_quadrant hk_le (neg_kappa_le_termY_of_termX_le hk_le)).trans hQ0

/-- **Proposition 5.4(2) (`L668–672`, `L725–729`, Fig. 1(b))**: when `𝒮 ≠ ∅` and `ASS1` holds,
`𝒩(Δ_{κ,P})` has a positive-slope lower edge from `(s₀ κ, -κ)` to `(termX eq k*, termY k*)` of
minimal slope `minSlope eq hS > 0`. -/
theorem momentNewtonPolygon_positive_slope_of_nonempty {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty) :
    0 < minSlope eq hS ∧
      ∃ k_star ∈ slopeTerms eq,
        minSlope eq hS = edgeSlope eq k_star ∧
        eq.s₀ * (eq.κ : ℝ) < termX eq k_star ∧
        -(eq.κ : ℝ) < termY (eq.terms k_star) ∧
        segment ℝ (eq.s₀ * (eq.κ : ℝ), -(eq.κ : ℝ))
          (termX eq k_star, termY (eq.terms k_star)) ⊆ momentNewtonPolygon eq ∧
        (∀ p ∈ segment ℝ (eq.s₀ * (eq.κ : ℝ), -(eq.κ : ℝ))
          (termX eq k_star, termY (eq.terms k_star)),
          p.2 + (eq.κ : ℝ) = minSlope eq hS * (p.1 - eq.s₀ * (eq.κ : ℝ))) ∧
        (∀ p ∈ momentNewtonPolygon eq,
          minSlope eq hS * (p.1 - eq.s₀ * (eq.κ : ℝ)) ≤ p.2 + (eq.κ : ℝ)) := by
  obtain ⟨k_star, hk_mem, hmin_eq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
  have hk_gt : eq.s₀ * (eq.κ : ℝ) < termX eq k_star := (mem_slopeTerms_iff eq k_star).mp hk_mem
  have hseg_sub := (convex_momentNewtonPolygon eq).segment_subset
    (point_mem_momentNewtonPolygon eq) (term_point_mem_momentNewtonPolygon eq k_star)
  have hseg_eq : ∀ p ∈ segment ℝ (eq.s₀ * (eq.κ : ℝ), -(eq.κ : ℝ))
      (termX eq k_star, termY (eq.terms k_star)),
      p.2 + (eq.κ : ℝ) = minSlope eq hS * (p.1 - eq.s₀ * (eq.κ : ℝ)) := by
    intro p hp; rw [segment_eq_image'] at hp; rcases hp with ⟨θ, _, rfl⟩
    have hmul : minSlope eq hS * (termX eq k_star - eq.s₀ * (eq.κ : ℝ)) =
        (eq.κ : ℝ) + termY (eq.terms k_star) := by
      rw [hmin_eq, edgeSlope_def, div_mul_cancel₀ _ (sub_pos.mpr hk_gt).ne']
    simp only [Prod.fst_add, Prod.snd_add]
    calc -(eq.κ : ℝ) + θ * (termY (eq.terms k_star) - -(eq.κ : ℝ)) + (eq.κ : ℝ)
        = θ * ((eq.κ : ℝ) + termY (eq.terms k_star)) := by ring
      _ = minSlope eq hS * (eq.s₀ * (eq.κ : ℝ) + θ * (termX eq k_star - eq.s₀ * (eq.κ : ℝ)) -
            eq.s₀ * (eq.κ : ℝ)) := by rw [← hmul]; ring
  exact ⟨minSlope_pos hAss1 hS, k_star, hk_mem, hmin_eq, hk_gt,
    by linarith [hAss1.add_termY_pos k_star], hseg_sub, hseg_eq,
    fun p hp ↦ mem_momentNewtonPolygon_slope_ineq hAss1 hS hp⟩

end NewtonPolygonGeom

/-! ### Definition 5.5 and Proposition 5.6: Critical Value and Newton Polygon Inequalities -/

section CriticalValueAndIneq

/-- **Definition 5.5 (`\label{DefSigmac}`, `L731–737`)**: The critical Gevrey value `σ_c` of
`(EQ1)`, equal to `0` if `𝒮 = ∅` and `(minSlope)⁻¹` if `𝒮 ≠ ∅`. -/
noncomputable def criticalValue {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) : ℝ :=
  if h : (slopeTerms eq).Nonempty then (minSlope eq h)⁻¹ else 0

/-- Definitional unfolding of `criticalValue`. -/
theorem criticalValue_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    criticalValue eq =
      if h : (slopeTerms eq).Nonempty then (minSlope eq h)⁻¹ else 0 := by rw [criticalValue]

/-- When `𝒮 = ∅`, `criticalValue eq = 0` (`L734`). -/
@[simp]
theorem criticalValue_of_empty {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : slopeTerms eq = ∅) : criticalValue eq = 0 := by
  have hnot : ¬ (slopeTerms eq).Nonempty := by rw [hS]; simp
  rw [criticalValue_def, dite_eq_right hnot]

/-- When `𝒮 ≠ ∅`, `criticalValue eq = (minSlope eq hS)⁻¹` (`L735`). -/
theorem criticalValue_of_nonempty {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (hS : (slopeTerms eq).Nonempty) : criticalValue eq = (minSlope eq hS)⁻¹ := by
  rw [criticalValue_def, dite_eq_left hS]

/-- Nonnegativity `0 ≤ criticalValue eq` under `SatisfiesAss1 eq` (`L732`). -/
theorem criticalValue_nonneg {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) : 0 ≤ criticalValue eq := by
  by_cases hS : (slopeTerms eq).Nonempty
  · rw [criticalValue_of_nonempty eq hS]; exact (inv_pos.mpr (minSlope_pos hAss1 hS)).le
  · rw [criticalValue_of_empty eq (Finset.not_nonempty_iff_eq_empty.mp hS)]

/-- Strict positivity `0 < criticalValue eq` when `𝒮 ≠ ∅` under `SatisfiesAss1 eq`. -/
theorem criticalValue_pos_of_nonempty {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty) : 0 < criticalValue eq := by
  rw [criticalValue_of_nonempty eq hS]; exact inv_pos.mpr (minSlope_pos hAss1 hS)

/-- Characterization `criticalValue eq = 0 ↔ slopeTerms eq = ∅` under `SatisfiesAss1 eq`. -/
theorem criticalValue_eq_zero_iff {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) : criticalValue eq = 0 ↔ slopeTerms eq = ∅ := by
  refine ⟨fun h0 ↦ ?_, criticalValue_of_empty eq⟩
  by_contra hne
  exact (criticalValue_pos_of_nonempty hAss1 (Finset.nonempty_iff_ne_empty.mpr hne)).ne' h0

/-- Exact formula for `criticalValue eq` when `𝒮 ≠ ∅` (`L735`). -/
theorem criticalValue_eq_formula {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty) :
    ∃ k_star ∈ slopeTerms eq,
      criticalValue eq =
        (termX eq k_star - eq.s₀ * (eq.κ : ℝ)) / ((eq.κ : ℝ) + termY (eq.terms k_star)) ∧
      ∀ k ∈ slopeTerms eq,
        (termX eq k - eq.s₀ * (eq.κ : ℝ)) / ((eq.κ : ℝ) + termY (eq.terms k)) ≤
          criticalValue eq := by
  obtain ⟨k_star, hk_mem, hmin_eq⟩ := exists_mem_slopeTerms_eq_minSlope eq hS
  refine ⟨k_star, hk_mem, by rw [criticalValue_of_nonempty eq hS, hmin_eq, edgeSlope_def, inv_div],
    fun k hk ↦ ?_⟩
  rw [criticalValue_of_nonempty eq hS]
  have hinv := inv_anti₀ (minSlope_pos hAss1 hS) (minSlope_le eq hS hk)
  rwa [edgeSlope_def, inv_div] at hinv

/-- **Proposition 5.6 (`\label{IneqMomentNewtonPolygon}`, `L741–773`)**: for every `σ ≥ σ_c`
and every monomial term `k` in `P`,
`(σ + s₀) * (κ + v - ∑ ℓ, r_ℓ i_ℓ) ≥ s₀ v + ∑ ℓ, r_ℓ λ(s q_ℓ)`. -/
theorem ineq_of_ge_criticalValue {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσ : criticalValue eq ≤ σ) (k : Fin eq.numTerms) :
    eq.s₀ * ((eq.terms k).v : ℝ) +
        ∑ ℓ : Fin (eq.terms k).n,
          ((eq.terms k).r ℓ : ℝ) * ∑ d : Fin N, eq.s d * ((eq.terms k).q ℓ d : ℝ) ≤
      (σ + eq.s₀) *
        ((eq.κ : ℝ) + ((eq.terms k).v : ℝ) -
          ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ)) := by
  have hY_pos : 0 < (eq.κ : ℝ) + termY (eq.terms k) := hAss1.add_termY_pos k
  have hmain : termX eq k - eq.s₀ * (eq.κ : ℝ) ≤ σ * ((eq.κ : ℝ) + termY (eq.terms k)) := by
    by_cases hk : k ∈ slopeTerms eq
    · have hS : (slopeTerms eq).Nonempty := ⟨k, hk⟩
      have hinv := inv_anti₀ (minSlope_pos hAss1 hS) (minSlope_le eq hS hk)
      rw [edgeSlope_def, inv_div, ← criticalValue_of_nonempty eq hS] at hinv
      exact (div_le_iff₀ hY_pos).mp (hinv.trans hσ)
    · rw [mem_slopeTerms_iff, not_lt] at hk
      exact (sub_nonpos.mpr hk).trans
        (mul_nonneg ((criticalValue_nonneg hAss1).trans hσ) hY_pos.le)
  have hX_eq : termX eq k =
      eq.s₀ * (∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ)) +
        ∑ ℓ : Fin (eq.terms k).n,
          ((eq.terms k).r ℓ : ℝ) * ∑ d : Fin N, eq.s d * ((eq.terms k).q ℓ d : ℝ) := by
    simp only [termX_def, weightedOrder_def, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [hX_eq, termY_def] at hmain; linarith

end CriticalValueAndIneq

end Papers.arxiv_2309_01702
