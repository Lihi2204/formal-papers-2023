module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HalfLineRenewal
public import Papers.arxiv_2311_14176.GraphicalModel

/-!
# Coupled Random Walks, Difference Process, and Renewal Functions

Defines the rate kernels, generators, and transition semigroups for the system of two coupled
random walks $\mathrm{CRW}(\mathbb{T}^d_N)$, the defect-free double-rate walk $Z_t^0$, and the
difference process $Z_t = X_t - Y_t$ with defect operator $R$ at the origin, together with the
renewal functions $f$, $g$, $u$, $\tilde g$, and $\tilde u$ governing the local smoothness proof.

## Main declarations

* `Papers.«arxiv-2311.14176».crwRate`, `Papers.«arxiv-2311.14176».crwTransition`: jump rate kernel
  and transition matrix of $\mathrm{CRW}(\mathbb{T}^d_N)$ on
  `(Fin d → ZMod N) × (Fin d → ZMod N)`.
* `Papers.«arxiv-2311.14176».diffFreeRate`, `Papers.«arxiv-2311.14176».diffFreeGenerator`,
  `Papers.«arxiv-2311.14176».diffFreeKernel`: double-rate generator $A_0 = 2 L^{\mathrm{RW}}$ and
  transition kernel $S_t^0 = e^{t A_0}$ of $Z_t^0$.
* `Papers.«arxiv-2311.14176».diffDefectOp`, `Papers.«arxiv-2311.14176».diffRate`,
  `Papers.«arxiv-2311.14176».diffGenerator`, `Papers.«arxiv-2311.14176».diffKernel`: defect
  operator $R$, jump rate kernel, perturbed generator $A = A_0 + R$, and transition kernel
  $S_t = e^{t A}$ of the difference process $Z_t = X_t - Y_t$.
* `Papers.«arxiv-2311.14176».renewalKernelF`, `Papers.«arxiv-2311.14176».renewalSourceG`,
  `Papers.«arxiv-2311.14176».renewalUnknownU`, `Papers.«arxiv-2311.14176».renewalMajorantG`,
  `Papers.«arxiv-2311.14176».renewalMajorantU`: renewal kernel $f(t)$, source term $g(t)$,
  unknown $u(t)$, and scaled majorants $\tilde g(t)$ and $\tilde u(t)$.

## Source correspondence

* `main.tex` (`arXiv:2311.14176`), Sections 3.1, 3.2, 4.1 (`eq:f`,
  `eq:g-u`), and 4.3 (`eq:u-tilde`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix

/-! ### 1. Coupled Random Walks $\mathrm{CRW}(\mathbb{T}^d_N)$ -/

/-- Jump rate kernel of $\mathrm{CRW}(\mathbb{T}^d_N)$ on `(Fin d → ZMod N) × (Fin d → ZMod N)`.
At each unit-rate ring of an edge `e` of `discreteTorusGraph d N`, the two particles transition
independently via `sym2EdgeAvgMatrix e`. -/
def crwRate (d N : ℕ) [NeZero N]
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) : ℝ :=
  if p = q then 0
  else ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
    sym2EdgeAvgMatrix e p.1 q.1 * sym2EdgeAvgMatrix e p.2 q.2

/-- Definitional expansion of `crwRate`. -/
theorem crwRate_def (d N : ℕ) [NeZero N]
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwRate d N p q = if p = q then 0 else ∑ e ∈ (discreteTorusGraph d N).edgeFinset,
      sym2EdgeAvgMatrix e p.1 q.1 * sym2EdgeAvgMatrix e p.2 q.2 := by rfl

@[simp, grind =]
theorem crwRate_self (d N : ℕ) [NeZero N] (p : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwRate d N p p = 0 := by simp [crwRate]

/-- Symmetry of `crwRate` (reversibility with respect to counting measure). -/
theorem crwRate_symm (d N : ℕ) [NeZero N]
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    crwRate d N p q = crwRate d N q p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [crwRate, hpq, hqp, ↓reduceIte]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hs1 : sym2EdgeAvgMatrix e p.1 q.1 = sym2EdgeAvgMatrix e q.1 p.1 := by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (isSymm_sym2EdgeAvgMatrix e).eq q.1) p.1
    have hs2 : sym2EdgeAvgMatrix e p.2 q.2 = sym2EdgeAvgMatrix e q.2 p.2 := by
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun (isSymm_sym2EdgeAvgMatrix e).eq q.2) p.2
    rw [hs1, hs2]

/-- Nonnegativity of `crwRate`. -/
theorem crwRate_nonneg (d N : ℕ) [NeZero N]
    (p q : (Fin d → ZMod N) × (Fin d → ZMod N)) :
    0 ≤ crwRate d N p q := by
  rw [crwRate_def]; split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun e _ ↦ mul_nonneg
      ((isStochasticMatrix_sym2EdgeAvgMatrix e).nonneg p.1 q.1)
      ((isStochasticMatrix_sym2EdgeAvgMatrix e).nonneg p.2 q.2)

/-- `crwRate` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_crwRate (d N : ℕ) [NeZero N] : HasNonnegOffDiag (crwRate d N) :=
  hasNonnegOffDiag_of_nonneg (crwRate_nonneg d N)

/-- Transition matrix $\mathbf{P}^{\mathrm{CRW}}_{p}( (X_t, Y_t) = q )$ of
$\mathrm{CRW}(\mathbb{T}^d_N)$ at time `t`. -/
def crwTransition (d N : ℕ) [NeZero N] (t : ℝ) :
    Matrix ((Fin d → ZMod N) × (Fin d → ZMod N)) ((Fin d → ZMod N) × (Fin d → ZMod N)) ℝ :=
  heatKernelMatrix (crwRate d N) t

/-- Definitional expansion of `crwTransition`. -/
theorem crwTransition_def (d N : ℕ) [NeZero N] (t : ℝ) :
    crwTransition d N t = heatKernelMatrix (crwRate d N) t := by rfl

/-! ### 2. Defect-Free Walk $Z_t^0$ and Perturbed Difference Process $Z_t = X_t - Y_t$ -/

/-- Double-rate jump kernel $2 q^{\mathrm{RW}}$ of the independent-walk difference $Z_t^0$. -/
def diffFreeRate (d N : ℕ) (x y : Fin d → ZMod N) : ℝ :=
  2 * torusSrwRate d N x y

/-- Definitional expansion of `diffFreeRate`. -/
theorem diffFreeRate_def (d N : ℕ) :
    diffFreeRate d N = fun x y ↦ 2 * torusSrwRate d N x y := by rfl

@[simp, grind =]
theorem diffFreeRate_apply (d N : ℕ) (x y : Fin d → ZMod N) :
    diffFreeRate d N x y = 2 * torusSrwRate d N x y := by rfl

/-- Infinitesimal generator $A_0 = 2 L^{\mathrm{RW}}$ of the defect-free walk $Z_t^0$. -/
def diffFreeGenerator (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) : ℝ :=
  2 * jumpGenerator (torusSrwRate d N) ψ z

/-- Definitional expansion of `diffFreeGenerator`. -/
theorem diffFreeGenerator_def (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    diffFreeGenerator d N ψ = fun z ↦ 2 * jumpGenerator (torusSrwRate d N) ψ z := by rfl

@[simp, grind =]
theorem diffFreeGenerator_apply (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    (z : Fin d → ZMod N) :
    diffFreeGenerator d N ψ z = 2 * jumpGenerator (torusSrwRate d N) ψ z := by rfl

/-- `jumpGenerator (diffFreeRate d N)` coincides with `diffFreeGenerator d N`. -/
theorem jumpGenerator_diffFreeRate (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    jumpGenerator (diffFreeRate d N) ψ = diffFreeGenerator d N ψ :=
  jumpGenerator_smul_left (2 : ℝ) (torusSrwRate d N) ψ

/-- Transition kernel $S_t^0 = e^{t A_0}$ of the defect-free walk $Z_t^0$. -/
def diffFreeKernel (d N : ℕ) [NeZero N] (t : ℝ) : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  heatKernelMatrix (diffFreeRate d N) t

/-- Definitional expansion of `diffFreeKernel`. -/
theorem diffFreeKernel_def (d N : ℕ) [NeZero N] (t : ℝ) :
    diffFreeKernel d N t = heatKernelMatrix (diffFreeRate d N) t := by rfl

/-- Defect operator $R$ at the origin and its nearest neighbors (`main.tex` lines 474–478). -/
def diffDefectOp (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) : ℝ :=
  if z = 0 then -(1 / 2 : ℝ) * diffFreeGenerator d N ψ 0
  else if (discreteTorusGraph d N).Adj 0 z then
    -(1 / 2 : ℝ) * (ψ 0 - ψ z) + (1 / 4 : ℝ) * (ψ (-z) - ψ z)
  else 0

/-- Definitional expansion of `diffDefectOp`. -/
theorem diffDefectOp_def (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) :
    diffDefectOp d N ψ z =
      if z = 0 then -(1 / 2 : ℝ) * diffFreeGenerator d N ψ 0
      else if (discreteTorusGraph d N).Adj 0 z then
        -(1 / 2 : ℝ) * (ψ 0 - ψ z) + (1 / 4 : ℝ) * (ψ (-z) - ψ z)
      else 0 := by rfl

/-- Jump rate kernel of the perturbed difference process $Z_t = X_t - Y_t$ (`A = A_0 + R`). -/
def diffRate (d N : ℕ) (z w : Fin d → ZMod N) : ℝ :=
  if z = w then 0
  else if z = 0 then torusSrwRate d N 0 w
  else if (discreteTorusGraph d N).Adj 0 z then
    (if w = 0 then (1 / 2 : ℝ) else 2 * torusSrwRate d N z w) +
      (if w = -z then (1 / 4 : ℝ) else 0)
  else 2 * torusSrwRate d N z w

/-- Definitional expansion of `diffRate`. -/
theorem diffRate_def (d N : ℕ) (z w : Fin d → ZMod N) :
    diffRate d N z w =
      if z = w then 0
      else if z = 0 then torusSrwRate d N 0 w
      else if (discreteTorusGraph d N).Adj 0 z then
        (if w = 0 then (1 / 2 : ℝ) else 2 * torusSrwRate d N z w) +
          (if w = -z then (1 / 4 : ℝ) else 0)
      else 2 * torusSrwRate d N z w := by rfl

@[simp, grind =]
theorem diffRate_self (d N : ℕ) (z : Fin d → ZMod N) : diffRate d N z z = 0 := by simp [diffRate]

/-- Nonnegativity of `diffRate`. -/
theorem diffRate_nonneg (d N : ℕ) (z w : Fin d → ZMod N) : 0 ≤ diffRate d N z w := by
  rw [diffRate_def]
  split_ifs <;> linarith [torusSrwRate_nonneg d N 0 w, torusSrwRate_nonneg d N z w]

/-- `diffRate` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_diffRate (d N : ℕ) : HasNonnegOffDiag (diffRate d N) :=
  hasNonnegOffDiag_of_nonneg (diffRate_nonneg d N)

/-- Symmetry of `diffRate d N`. -/
theorem diffRate_symm (d N : ℕ) (z w : Fin d → ZMod N) :
    diffRate d N z w = diffRate d N w z := by
  by_cases hzw : z = w
  · subst hzw; rfl
  · have hwz : w ≠ z := Ne.symm hzw
    rw [diffRate_def d N z w, diffRate_def d N w z]
    simp only [hzw, hwz, ↓reduceIte]
    by_cases hz0 : z = 0
    · subst hz0
      have hw0 : w ≠ 0 := hwz
      simp only [hw0, ↓reduceIte]
      by_cases hadj : (discreteTorusGraph d N).Adj 0 w
      · have hnz : (0 : Fin d → ZMod N) ≠ -w := fun h ↦ hw0 (neg_eq_zero.mp h.symm)
        simp only [hadj, hnz, ↓reduceIte, torusSrwRate_apply, add_zero]
      · have hadj' : ¬ (discreteTorusGraph d N).Adj w 0 := fun h ↦ hadj h.symm
        simp only [hadj, hadj', ↓reduceIte, torusSrwRate_apply, mul_zero]
    · simp only [hz0, ↓reduceIte]
      by_cases hw0 : w = 0
      · subst hw0
        by_cases hadj : (discreteTorusGraph d N).Adj 0 z
        · have hnz : (0 : Fin d → ZMod N) ≠ -z := fun h ↦ hz0 (neg_eq_zero.mp h.symm)
          simp only [hadj, hnz, ↓reduceIte, torusSrwRate_apply, add_zero]
        · have hadj' : ¬ (discreteTorusGraph d N).Adj z 0 := fun h ↦ hadj h.symm
          simp only [hadj, hadj', ↓reduceIte, torusSrwRate_apply, mul_zero]
      · simp only [hw0, ↓reduceIte]
        by_cases hadjz : (discreteTorusGraph d N).Adj 0 z
        · by_cases hadjw : (discreteTorusGraph d N).Adj 0 w
          · have hneg_iff : w = -z ↔ z = -w :=
              ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
            simp only [hadjz, hadjw, ↓reduceIte, hneg_iff, torusSrwRate_symm d N z w]
          · have hw_ne_negz : w ≠ -z := fun h ↦ by
              subst h
              have hneg := discreteTorusGraph_adj_neg d N 0 z
              simp only [neg_zero] at hneg
              exact hadjw (hneg.mpr hadjz)
            simp only [hadjz, hadjw, hw_ne_negz, ↓reduceIte, add_zero, torusSrwRate_symm d N z w]
        · by_cases hadjw : (discreteTorusGraph d N).Adj 0 w
          · have hz_ne_negw : z ≠ -w := fun h ↦ by
              subst h
              have hneg := discreteTorusGraph_adj_neg d N 0 w
              simp only [neg_zero] at hneg
              exact hadjz (hneg.mpr hadjw)
            simp only [hadjz, hadjw, hz_ne_negw, ↓reduceIte, add_zero, torusSrwRate_symm d N z w]
          · simp only [hadjz, hadjw, ↓reduceIte, torusSrwRate_symm d N z w]

/-- Perturbed infinitesimal generator $A = A_0 + R$ of the difference process $Z_t$. -/
def diffGenerator (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) : ℝ :=
  diffFreeGenerator d N ψ z + diffDefectOp d N ψ z

/-- Definitional expansion of `diffGenerator`. -/
theorem diffGenerator_def (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (z : Fin d → ZMod N) :
    diffGenerator d N ψ z = diffFreeGenerator d N ψ z + diffDefectOp d N ψ z := by rfl

/-- Transition kernel $S_t = e^{t A}$ of the difference process $Z_t$. -/
def diffKernel (d N : ℕ) [NeZero N] (t : ℝ) : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ :=
  heatKernelMatrix (diffRate d N) t

/-- Definitional expansion of `diffKernel`. -/
theorem diffKernel_def (d N : ℕ) [NeZero N] (t : ℝ) :
    diffKernel d N t = heatKernelMatrix (diffRate d N) t := by rfl

/-! ### 3. Canonical Unit Vector and Renewal Functions $f$, $g$, $u$, $\tilde g$, $\tilde u$ -/

/-- Canonical first coordinate unit vector $e_0 = (1, 0, \dots, 0) \in \mathbb{T}^d_N$ when
`1 ≤ d` (and `0` when `d = 0`). -/
def torusUnitVec (d N : ℕ) : Fin d → ZMod N :=
  if hd : 0 < d then Pi.single ⟨0, hd⟩ 1 else 0

/-- Definitional expansion of `torusUnitVec`. -/
theorem torusUnitVec_def (d N : ℕ) :
    torusUnitVec d N = if hd : 0 < d then Pi.single ⟨0, hd⟩ 1 else 0 := by rfl

/-- Causal renewal kernel $f(t)$ (`eq:f`, `main.tex` line 537; `0` for `t < 0`), expressed via
the neighbor sum $\sum_{|y|=1} \frac{1}{2}(S_t^0(0,0) - S_t^0(0,y) - S_t^0(e,0) + S_t^0(e,y))$. -/
def renewalKernelF (d N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  if t < 0 then 0
  else ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
    (1 / 2 : ℝ) * (diffFreeKernel d N t 0 0 - diffFreeKernel d N t 0 y -
      diffFreeKernel d N t (torusUnitVec d N) 0 + diffFreeKernel d N t (torusUnitVec d N) y)

/-- Definitional expansion of `renewalKernelF`. -/
theorem renewalKernelF_def (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalKernelF d N t = if t < 0 then 0
      else ∑ y ∈ (discreteTorusGraph d N).neighborFinset 0,
        (1 / 2 : ℝ) * (diffFreeKernel d N t 0 0 - diffFreeKernel d N t 0 y -
          diffFreeKernel d N t (torusUnitVec d N) 0 +
          diffFreeKernel d N t (torusUnitVec d N) y) := by rfl

/-- Causal renewal source function $g(t) = S_t^0(0, 0) - S_t^0(e_0, 0)$ (`eq:g-u`, `main.tex`
line 541; `0` for `t < 0`). -/
def renewalSourceG (d N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  if t < 0 then 0 else diffFreeKernel d N t 0 0 - diffFreeKernel d N t (torusUnitVec d N) 0

/-- Definitional expansion of `renewalSourceG`. -/
theorem renewalSourceG_def (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalSourceG d N t =
      if t < 0 then 0 else diffFreeKernel d N t 0 0 - diffFreeKernel d N t (torusUnitVec d N) 0 :=
  by rfl

/-- Causal renewal unknown $u(t) = S_t(0, 0) - S_t(e_0, 0)$ (`eq:g-u`, `main.tex` line 541;
`0` for `t < 0`). -/
def renewalUnknownU (d N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  if t < 0 then 0 else diffKernel d N t 0 0 - diffKernel d N t (torusUnitVec d N) 0

/-- Definitional expansion of `renewalUnknownU`. -/
theorem renewalUnknownU_def (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalUnknownU d N t =
      if t < 0 then 0 else diffKernel d N t 0 0 - diffKernel d N t (torusUnitVec d N) 0 := by rfl

/-- Scaled renewal majorant $\tilde g(t) = (d + 1/2) g(t)$ (`eq:u-tilde`, `main.tex` line 684). -/
def renewalMajorantG (d N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  ((d : ℝ) + 1 / 2) * renewalSourceG d N t

/-- Definitional expansion of `renewalMajorantG`. -/
theorem renewalMajorantG_def (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalMajorantG d N t = ((d : ℝ) + 1 / 2) * renewalSourceG d N t := by rfl

/-- Resolvent series majorant $\tilde u(t) = \sum_{k=1}^\infty \tilde g^{*k}(t)$ (`eq:u-tilde`,
`main.tex` line 684). -/
def renewalMajorantU (d N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  halfLineResolvent (renewalMajorantG d N) t

/-- Definitional expansion of `renewalMajorantU`. -/
theorem renewalMajorantU_def (d N : ℕ) [NeZero N] (t : ℝ) :
    renewalMajorantU d N t = halfLineResolvent (renewalMajorantG d N) t := by rfl

end Papers.arxiv_2311_14176
end
