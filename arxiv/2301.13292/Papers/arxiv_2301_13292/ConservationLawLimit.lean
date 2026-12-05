module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.EntropyFunctional
public import Papers.arxiv_2301_13292.EntropySolution
public import Papers.arxiv_2301_13292.SelfSimilarReduction

import Papers.arxiv_2301_13292.ClusterOptimality
import Papers.arxiv_2301_13292.RiemannAnsatz
import Papers.arxiv_2301_13292.VariationalBackward
import Papers.arxiv_2301_13292.VariationalTheorem

/-!
# Conservation-Law Limit (`a = 0`) and Remark 2

Formalizes Remark 2 (`\label{rem2}`, `NonltDiff.tex`, lines
427–441) of E. Yu. Panov, *On the structure of entropy solutions to the Riemann problem for a
degenerate nonlinear parabolic equation* (arXiv:2301.13292), under standard Lean axioms.
Remark 1 is formalized in `Papers.arxiv_2301_13292.ContinuumVariational`.

## Main declarations

- `riemannDim_of_forall_nonpos`, `riemannDim_of_eq_zero`, `mem_riemannCone_iff_monotone`,
  `isClosed_riemannCone_of_nonpos`: full dimension `d = n` and the closed polyhedral monotone
  cone `Ω = {ξ ∈ ℝ^n | Monotone ξ}` when `a ≤ 0`.
- `riemannAnsatz_of_nonpos_mem_Ioo`, `riemannSelfSimilarSol_of_zero_mem_Ioo`: piecewise-constant
  Kružkov self-similar profile `u(x/t) = u_k` on `(ξ_k, ξ_{k+1})`.
- `quadraticRiemannEntropy`, `riemannEntropy_of_nonpos_eq`,
  `riemannEntropy_zero_eq_quadraticRiemannEntropy`, `strictConvexOn_quadraticRiemannEntropy`,
  `existsUnique_isMinOn_quadraticRiemannEntropy`, `isMinOn_quadraticRiemannEntropy_of_monotone`:
  explicit quadratic entropy functional on `Fin n → ℝ`, direct elementary strict convexity,
  unique minimization on the monotone cone, and exact minimizer when `vVal` is monotone.
- `isKruzkovParabolicReduction_riemannSelfSimilarSol_of_isMinOn`,
  `isMinOn_of_isKruzkovParabolicReduction_riemannSelfSimilarSol`,
  `isKruzkovParabolicReduction_riemannSelfSimilarSol_iff_isMinOn`,
  `isKruzkovParabolicReduction_iff_isMinOn_quadratic`,
  `kruzkovParabolicReduction_minimizer`,
  `eq_riemannEntropyMinimizer_of_isKruzkovParabolicReduction`,
  `existsUnique_riemannSelfSimilarSol_isKruzkovParabolicReduction`,
  `burgers_shock_n2_kruzkov_witness`, `burgers_rarefaction_n2_kruzkov_witness`: full variational
  equivalence, existence, and uniqueness for Kružkov conservation-law entropy solutions via
  Theorem 1, together with `n = 2` Burgers shock and rarefaction witnesses.

## Source correspondence

`NonltDiff.tex` (Section 4, Remark 2 `\label{rem2}`, lines
427–441):
- Piecewise-constant ansatz and closed monotone cone: `riemannDim_of_eq_zero`,
  `mem_riemannCone_iff_monotone`, `isClosed_riemannCone_of_nonpos`,
  `riemannSelfSimilarSol_of_zero_mem_Ioo`.
- Quadratic entropy and elementary unique minimization: `quadraticRiemannEntropy`,
  `riemannEntropy_zero_eq_quadraticRiemannEntropy`, `strictConvexOn_quadraticRiemannEntropy`,
  `existsUnique_isMinOn_quadraticRiemannEntropy`.
- Variational Kružkov entropy equivalence, uniqueness, and `n = 2` Burgers witnesses:
  `isKruzkovParabolicReduction_riemannSelfSimilarSol_iff_isMinOn`,
  `isKruzkovParabolicReduction_iff_isMinOn_quadratic`,
  `kruzkovParabolicReduction_minimizer`,
  `existsUnique_riemannSelfSimilarSol_isKruzkovParabolicReduction`,
  `burgers_shock_n2_kruzkov_witness`, `burgers_rarefaction_n2_kruzkov_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Effective dimension and closed monotone cone (`a ≤ 0`) -/

section ConeGeometry

/-- When every diffusion coefficient is nonpositive (`aVal k ≤ 0`), the effective breakpoint
dimension equals `n`. -/
theorem riemannDim_of_forall_nonpos {n : ℕ} (hn : 0 < n) {aVal : Fin n → ℝ}
    (ha : ∀ k, aVal k ≤ 0) : riemannDim hn aVal = n :=
  riemannDim_of_nonpos hn (ha ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)

/-- For zero diffusion (`aVal = 0`), the effective breakpoint dimension equals `n`. -/
theorem riemannDim_of_eq_zero {n : ℕ} (hn : 0 < n) :
    riemannDim hn (fun _ ↦ (0 : ℝ)) = n :=
  riemannDim_of_nonpos hn (le_refl (0 : ℝ))

/-- When every diffusion coefficient is nonpositive, admissibility in `riemannCone` reduces to
coordinate monotonicity. -/
theorem mem_riemannCone_iff_monotone {n : ℕ} {hn : 0 < n} {aVal : Fin n → ℝ}
    (ha : ∀ k, aVal k ≤ 0) (ξ : Fin (riemannDim hn aVal) → ℝ) :
    ξ ∈ riemannCone hn aVal ↔ Monotone ξ := by
  rw [mem_riemannCone_iff, isAdmissibleRiemannVec_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi hpos ↦
    absurd hpos (not_lt.mpr (ha ⟨i + 1, Nat.lt_of_lt_of_le hi (riemannDim_le hn aVal)⟩))⟩⟩

/-- The monotone cone `{η : Fin d → ℝ | Monotone η}` is closed in `Fin d → ℝ`. -/
theorem isClosed_monotone_fin (d : ℕ) : IsClosed {η : Fin d → ℝ | Monotone η} := by
  rw [show {η : Fin d → ℝ | Monotone η} =
      ⋂ p : {p : Fin d × Fin d // p.1 ≤ p.2}, {η | η p.1.1 ≤ η p.1.2} from by
    ext η; simp [Monotone]]
  exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- The monotone cone `{η : Fin d → ℝ | Monotone η}` is convex in `Fin d → ℝ`. -/
theorem convex_monotone_fin (d : ℕ) : Convex ℝ {η : Fin d → ℝ | Monotone η} :=
  fun _ hη₁ _ hη₂ _ _ ha hb _ ↦ (hη₁.const_smul ha).add (hη₂.const_smul hb)

/-- When all diffusion coefficients are nonpositive, `riemannCone` is a closed polyhedral cone
in `Fin d → ℝ`. -/
theorem isClosed_riemannCone_of_nonpos {n : ℕ} (hn : 0 < n) {aVal : Fin n → ℝ}
    (ha : ∀ k, aVal k ≤ 0) : IsClosed (riemannCone hn aVal) := by
  rw [show riemannCone hn aVal = {ξ : Fin (riemannDim hn aVal) → ℝ | Monotone ξ} from
    Set.ext (mem_riemannCone_iff_monotone ha)]
  exact isClosed_monotone_fin (riemannDim hn aVal)

end ConeGeometry

/-! ### 2. Piecewise-constant self-similar Kružkov ansatz -/

section PiecewiseConstantAnsatz

/-- In the nonpositive-diffusion regime, `riemannAnsatz` evaluates to the constant state `u_k`
on every open interval `(ξ_k, ξ_{k+1})`. -/
theorem riemannAnsatz_of_nonpos_mem_Ioo {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha : ∀ j, aVal j ≤ 0)
    {ξ : Fin (riemannDim hn aVal) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn aVal) {x : ℝ}
    (hx1 : riemannBreak hn aVal ξ k < (x : EReal))
    (hx2 : (x : EReal) < riemannBreak hn aVal ξ (k + 1)) :
    riemannAnsatz hn uNode vVal aVal ξ x =
      uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn aVal))⟩ :=
  riemannAnsatz_eq_of_mem_Ioo_zero uNode vVal hξ hk (fun hkn ↦ ha ⟨k, hkn⟩) hx1 hx2

/-- Specialization of `riemannSelfSimilarSol` to zero diffusion on `(ξ_k, ξ_{k+1})`: whenever
`ξ_k < x / t < ξ_{k+1}`, the self-similar solution takes the constant state `u_k`. -/
theorem riemannSelfSimilarSol_of_zero_mem_Ioo {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k ≤ riemannDim hn (fun _ ↦ (0 : ℝ))) {p : ℝ × ℝ}
    (hx1 : riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ k < ((p.2 / p.1 : ℝ) : EReal))
    (hx2 : ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (k + 1)) :
    riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ p =
      uNode ⟨k, Nat.lt_succ_of_le (hk.trans (riemannDim_le hn (fun _ ↦ (0 : ℝ))))⟩ := by
  rw [riemannSelfSimilarSol_apply]
  exact riemannAnsatz_of_nonpos_mem_Ioo uNode vVal (fun _ ↦ le_rfl) hξ hk hx1 hx2

/-- On `upperHalfPlanePi`, to the left of the first breakpoint ray (`x < ξ_0 * t`), the
zero-diffusion self-similar solution takes the left boundary value `u_0`. -/
theorem riemannSelfSimilarSol_of_zero_lt {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ} (hξ : Monotone ξ)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlanePi)
    (hx : p.2 < ξ ⟨0, (riemannDim_of_eq_zero hn).symm ▸ hn⟩ * p.1) :
    riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ p = uNode 0 := by
  have ht : 0 < p.1 := (mem_upperHalfPlanePi p).mp hp
  have hx1 : riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ 0 < ((p.2 / p.1 : ℝ) : EReal) := by
    rw [riemannBreak_zero]; exact EReal.bot_lt_coe _
  have hx2 : ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ 1 := by
    rw [riemannBreak_succ hn (fun _ ↦ (0 : ℝ)) ξ ((riemannDim_of_eq_zero hn).symm ▸ hn),
      EReal.coe_lt_coe_iff]
    exact (div_lt_iff₀ ht).mpr hx
  exact riemannSelfSimilarSol_of_zero_mem_Ioo uNode vVal hξ (Nat.zero_le _) hx1 hx2

/-- On `upperHalfPlanePi`, between consecutive breakpoints (`ξ_k * t < x < ξ_{k+1} * t`), the
zero-diffusion self-similar solution takes the intermediate constant value `u_{k+1}`. -/
theorem riemannSelfSimilarSol_of_zero_between {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ} (hξ : Monotone ξ)
    {k : ℕ} (hk : k + 1 < n) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlanePi)
    (hx1 : ξ ⟨k, (riemannDim_of_eq_zero hn).symm ▸ (Nat.lt_of_succ_lt hk)⟩ * p.1 < p.2)
    (hx2 : p.2 < ξ ⟨k + 1, (riemannDim_of_eq_zero hn).symm ▸ hk⟩ * p.1) :
    riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ p =
      uNode ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := by
  have ht : 0 < p.1 := (mem_upperHalfPlanePi p).mp hp
  have hd : riemannDim hn (fun _ ↦ (0 : ℝ)) = n := riemannDim_of_eq_zero hn
  have h1 : riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (k + 1) < ((p.2 / p.1 : ℝ) : EReal) := by
    rw [riemannBreak_succ hn (fun _ ↦ (0 : ℝ)) ξ (hd.symm ▸ Nat.lt_of_succ_lt hk),
      EReal.coe_lt_coe_iff]
    exact (lt_div_iff₀ ht).mpr hx1
  have h2 : ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (k + 2) := by
    rw [riemannBreak_succ hn (fun _ ↦ (0 : ℝ)) ξ (hd.symm ▸ hk), EReal.coe_lt_coe_iff]
    exact (div_lt_iff₀ ht).mpr hx2
  exact riemannSelfSimilarSol_of_zero_mem_Ioo uNode vVal hξ (hd.symm ▸ hk.le) h1 h2

/-- On `upperHalfPlanePi`, to the right of the last breakpoint ray (`ξ_{n-1} * t < x`), the
zero-diffusion self-similar solution takes the right boundary value `u_n`. -/
theorem riemannSelfSimilarSol_of_zero_gt {n : ℕ} {hn : 0 < n} (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ} (hξ : Monotone ξ)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlanePi)
    (hx : ξ ⟨n - 1, (riemannDim_of_eq_zero hn).symm ▸ Nat.sub_lt hn zero_lt_one⟩ * p.1 < p.2) :
    riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ p = uNode (Fin.last n) := by
  have ht : 0 < p.1 := (mem_upperHalfPlanePi p).mp hp
  have hd : riemannDim hn (fun _ ↦ (0 : ℝ)) = n := riemannDim_of_eq_zero hn
  have hx1 : riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ n < ((p.2 / p.1 : ℝ) : EReal) := by
    rw [show riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ n =
          riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ ((n - 1) + 1) from
        congrArg _ (Nat.sub_add_cancel hn).symm,
      riemannBreak_succ hn (fun _ ↦ (0 : ℝ)) ξ (hd.symm ▸ Nat.sub_lt hn zero_lt_one),
      EReal.coe_lt_coe_iff]
    exact (lt_div_iff₀ ht).mpr hx
  have hx2 : ((p.2 / p.1 : ℝ) : EReal) < riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (n + 1) := by
    rw [show riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (n + 1) =
          riemannBreak hn (fun _ ↦ (0 : ℝ)) ξ (riemannDim hn (fun _ ↦ (0 : ℝ)) + 1) from
        congrArg _ (congrArg (· + 1) hd.symm),
      riemannBreak_succ_dim]
    exact EReal.coe_lt_top _
  have hres := riemannSelfSimilarSol_of_zero_mem_Ioo uNode vVal hξ hd.ge hx1 hx2
  simpa [Fin.last] using hres

end PiecewiseConstantAnsatz

/-! ### 3. Quadratic conservation-law entropy on `Fin n → ℝ` -/

section QuadraticEntropy

/-- Explicit quadratic conservation-law entropy functional on `Fin n → ℝ`. -/
def quadraticRiemannEntropy {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ)
    (η : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) * (η k - vVal k) ^ 2

/-- Unapplied defining formula for `quadraticRiemannEntropy`. -/
theorem quadraticRiemannEntropy_def {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    quadraticRiemannEntropy uNode vVal = fun η ↦
      (1 / 2 : ℝ) * ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) * (η k - vVal k) ^ 2 := by
  ext η; rw [quadraticRiemannEntropy]

/-- Pointwise evaluation formula for `quadraticRiemannEntropy`. -/
@[simp]
theorem quadraticRiemannEntropy_apply {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ)
    (η : Fin n → ℝ) :
    quadraticRiemannEntropy uNode vVal η =
      2⁻¹ * ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) * (η k - vVal k) ^ 2 := by
  rw [quadraticRiemannEntropy, one_div]

/-- `quadraticRiemannEntropy` vanishes at `vVal`. -/
theorem quadraticRiemannEntropy_self {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) :
    quadraticRiemannEntropy uNode vVal vVal = 0 := by
  simp [quadraticRiemannEntropy_apply]

/-- Nonnegativity of `quadraticRiemannEntropy` whenever `uNode` is monotone. -/
theorem quadraticRiemannEntropy_nonneg {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : Monotone uNode) (vVal η : Fin n → ℝ) :
    0 ≤ quadraticRiemannEntropy uNode vVal η := by
  rw [quadraticRiemannEntropy_apply]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _))
  exact sub_nonneg.mpr (hu_mono k.castSucc_le_succ)

/-- In the nonpositive-diffusion regime, `riemannEntropy` reduces to the weighted sum of
squares on `Fin n`. -/
theorem riemannEntropy_of_nonpos_eq {n : ℕ} (hn : 0 < n) (uNode : Fin (n + 1) → ℝ)
    (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha : ∀ k, aVal k ≤ 0)
    (ξ : Fin (riemannDim hn aVal) → ℝ) :
    riemannEntropy hn uNode vVal aVal ξ =
      (1 / 2 : ℝ) * ∑ k : Fin n, (uNode k.succ - uNode k.castSucc) *
        (ξ ⟨k.val, fin_lt_riemannDim_of_nonpos hn (ha k)⟩ - vVal k) ^ 2 := by
  rw [riemannEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riemannEntropyTerm_of_nonpos hn uNode vVal aVal (ha k) ξ, mul_assoc]

/-- Exact identification of `riemannEntropy` with `quadraticRiemannEntropy` along the canonical
dimension equivalence `Fin d ≃ Fin n` whenever all diffusion coefficients are nonpositive. -/
theorem riemannEntropy_nonpos_eq_quadraticRiemannEntropy {n : ℕ} (hn : 0 < n)
    (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) {aVal : Fin n → ℝ} (ha : ∀ k, aVal k ≤ 0)
    (η : Fin n → ℝ) :
    riemannEntropy hn uNode vVal aVal (η ∘ finCongr (riemannDim_of_forall_nonpos hn ha)) =
      quadraticRiemannEntropy uNode vVal η := by
  rw [riemannEntropy_of_nonpos_eq hn uNode vVal ha, quadraticRiemannEntropy_apply, one_div]
  congr 1

/-- Exact identification of `riemannEntropy` with `quadraticRiemannEntropy` for zero diffusion
along `finCongr (riemannDim_of_nonpos hn (le_refl (0 : ℝ)))`. -/
theorem riemannEntropy_zero_eq_quadraticRiemannEntropy {n : ℕ} (hn : 0 < n)
    (uNode : Fin (n + 1) → ℝ) (vVal : Fin n → ℝ) (η : Fin n → ℝ) :
    riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ))
        (η ∘ finCongr (riemannDim_of_nonpos hn (le_refl (0 : ℝ)))) =
      quadraticRiemannEntropy uNode vVal η :=
  riemannEntropy_nonpos_eq_quadraticRiemannEntropy hn uNode vVal (fun _ ↦ le_rfl) η

/-- Elementary direct proof that `quadraticRiemannEntropy` is strictly convex on `Set.univ`
whenever `uNode` is strictly increasing. -/
theorem strictConvexOn_quadraticRiemannEntropy {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (quadraticRiemannEntropy uNode vVal) := by
  refine ⟨convex_univ, fun η₁ _ η₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  have hb_eq : b = 1 - a := by linarith
  have hid : ∀ k : Fin n,
      (uNode k.succ - uNode k.castSucc) * (a * η₁ k + b * η₂ k - vVal k) ^ 2 =
        a * ((uNode k.succ - uNode k.castSucc) * (η₁ k - vVal k) ^ 2) +
        b * ((uNode k.succ - uNode k.castSucc) * (η₂ k - vVal k) ^ 2) -
        a * b * (uNode k.succ - uNode k.castSucc) * (η₁ k - η₂ k) ^ 2 := fun k ↦ by
    rw [hb_eq]; ring
  have hle : ∀ k ∈ Finset.univ,
      (uNode k.succ - uNode k.castSucc) * (a * η₁ k + b * η₂ k - vVal k) ^ 2 ≤
        a * ((uNode k.succ - uNode k.castSucc) * (η₁ k - vVal k) ^ 2) +
        b * ((uNode k.succ - uNode k.castSucc) * (η₂ k - vVal k) ^ 2) := fun k _ ↦ by
    have hdu : 0 ≤ uNode k.succ - uNode k.castSucc :=
      sub_nonneg.mpr (hu_mono.monotone k.castSucc_le_succ)
    have hnn : 0 ≤ a * b * (uNode k.succ - uNode k.castSucc) * (η₁ k - η₂ k) ^ 2 := by positivity
    linarith [hid k]
  have hlt : (uNode k₀.succ - uNode k₀.castSucc) * (a * η₁ k₀ + b * η₂ k₀ - vVal k₀) ^ 2 <
      a * ((uNode k₀.succ - uNode k₀.castSucc) * (η₁ k₀ - vVal k₀) ^ 2) +
      b * ((uNode k₀.succ - uNode k₀.castSucc) * (η₂ k₀ - vVal k₀) ^ 2) := by
    have hdu : 0 < uNode k₀.succ - uNode k₀.castSucc := sub_pos.mpr (hu_mono k₀.castSucc_lt_succ)
    have hdiff : η₁ k₀ - η₂ k₀ ≠ 0 := sub_ne_zero.mpr hk₀
    have hpos : 0 < a * b * (uNode k₀.succ - uNode k₀.castSucc) * (η₁ k₀ - η₂ k₀) ^ 2 := by
      positivity
    linarith [hid k₀]
  have hsum := Finset.sum_lt_sum hle ⟨k₀, Finset.mem_univ k₀, hlt⟩
  simp only [quadraticRiemannEntropy_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  nlinarith

/-- Direct existence and uniqueness of the constrained minimizer of `quadraticRiemannEntropy` on
the closed monotone cone `{η : Fin n → ℝ | Monotone η}`. -/
theorem existsUnique_isMinOn_quadraticRiemannEntropy {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) :
    ∃! η₀ ∈ {η : Fin n → ℝ | Monotone η},
      IsMinOn (quadraticRiemannEntropy uNode vVal) {η : Fin n → ℝ | Monotone η} η₀ := by
  let c : ℝ := quadraticRiemannEntropy uNode vVal 0
  let R : ℝ := ∑ k : Fin n,
    (|vVal k| + Real.sqrt (2 * c / (uNode k.succ - uNode k.castSucc)))
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  let K : Set (Fin n → ℝ) := Metric.closedBall 0 R ∩ {η : Fin n → ℝ | Monotone η}
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).inter_right (isClosed_monotone_fin n)
  have h0_mem : (0 : Fin n → ℝ) ∈ K :=
    ⟨Metric.mem_closedBall_self hR_nonneg, fun _ _ _ ↦ le_rfl⟩
  have hcont : Continuous (quadraticRiemannEntropy uNode vVal) := by
    rw [quadraticRiemannEntropy_def]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (((continuous_apply k).sub continuous_const).pow 2))
  obtain ⟨η₀, hη₀K, hη₀_min⟩ := hK_cpct.exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn
  have hmin : IsMinOn (quadraticRiemannEntropy uNode vVal) {η : Fin n → ℝ | Monotone η} η₀ := by
    intro η hη
    by_cases hEc : quadraticRiemannEntropy uNode vVal η ≤ c
    · refine hη₀_min ⟨?_, hη⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
      intro k
      have hdu : 0 < uNode k.succ - uNode k.castSucc :=
        sub_pos.mpr (hu_mono k.castSucc_lt_succ)
      have hterm_le : (1 / 2 : ℝ) * (uNode k.succ - uNode k.castSucc) * (η k - vVal k) ^ 2 ≤
          c := by
        have hnonneg : ∀ j ∈ Finset.univ,
            0 ≤ (uNode j.succ - uNode j.castSucc) * (η j - vVal j) ^ 2 := fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (hu_mono.monotone j.castSucc_le_succ)) (sq_nonneg _)
        have h1 := Finset.single_le_sum hnonneg (Finset.mem_univ k)
        rw [quadraticRiemannEntropy_apply] at hEc
        linarith
      have hsq : (η k - vVal k) ^ 2 ≤ 2 * c / (uNode k.succ - uNode k.castSucc) :=
        (le_div_iff₀ hdu).mpr (by linarith)
      have hsqrt : |η k - vVal k| ≤ Real.sqrt (2 * c / (uNode k.succ - uNode k.castSucc)) :=
        Real.abs_le_sqrt hsq
      have hηk : |η k| ≤ |vVal k| + Real.sqrt (2 * c / (uNode k.succ - uNode k.castSucc)) := by
        have htri := abs_add_le (η k - vVal k) (vVal k)
        rw [sub_add_cancel] at htri
        linarith
      have hR_le : |vVal k| + Real.sqrt (2 * c / (uNode k.succ - uNode k.castSucc)) ≤ R :=
        Finset.single_le_sum (f := fun j : Fin n ↦
          |vVal j| + Real.sqrt (2 * c / (uNode j.succ - uNode j.castSucc)))
          (fun j _ ↦ add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ k)
      rw [Real.norm_eq_abs]
      exact hηk.trans hR_le
    · exact (hη₀_min h0_mem).trans (lt_of_not_ge hEc).le
  refine ⟨η₀, ⟨hη₀K.2, hmin⟩, fun η ⟨hη_cone, hη_min⟩ ↦ ?_⟩
  exact ((strictConvexOn_quadraticRiemannEntropy hu_mono vVal).subset (Set.subset_univ _)
    (convex_monotone_fin n)).eq_of_isMinOn hη_min hmin hη_cone hη₀K.2

/-- When `vVal` is monotone, `vVal` lies in the monotone cone, attains zero quadratic entropy,
and minimizes `quadraticRiemannEntropy` on the monotone cone. -/
theorem isMinOn_quadraticRiemannEntropy_of_monotone {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) {vVal : Fin n → ℝ} (hv : Monotone vVal) :
    vVal ∈ {η : Fin n → ℝ | Monotone η} ∧
      quadraticRiemannEntropy uNode vVal vVal = 0 ∧
      IsMinOn (quadraticRiemannEntropy uNode vVal) {η : Fin n → ℝ | Monotone η} vVal :=
  ⟨hv, quadraticRiemannEntropy_self uNode vVal, fun η _ ↦ by
    rw [quadraticRiemannEntropy_self]
    exact quadraticRiemannEntropy_nonneg hu_mono.monotone vVal η⟩

/-- When `vVal` is monotone and `aVal = 0`, `riemannEntropyMinimizer` equals `vVal` transferred
along the canonical dimension equivalence `finCongr`. -/
theorem riemannEntropyMinimizer_zero_of_monotone {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) {vVal : Fin n → ℝ}
    (hv : Monotone vVal) :
    riemannEntropyMinimizer hn uNode vVal (fun _ ↦ (0 : ℝ)) =
      vVal ∘ finCongr (riemannDim_of_nonpos hn (le_refl (0 : ℝ))) := by
  let e := finCongr (riemannDim_of_eq_zero hn)
  let ξ₀ := vVal ∘ e
  have hξ₀_cone : ξ₀ ∈ riemannCone hn (fun _ ↦ (0 : ℝ)) := by
    rw [mem_riemannCone_iff_monotone (fun _ ↦ le_rfl)]
    intro i j hij
    exact hv (by simpa [e] using hij)
  have hξ₀_min : IsMinOn (riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)))
      (riemannCone hn (fun _ ↦ (0 : ℝ))) ξ₀ := by
    intro η hη
    rw [show ξ₀ = vVal ∘ e from rfl, riemannEntropy_zero_eq_quadraticRiemannEntropy,
      quadraticRiemannEntropy_self]
    exact riemannEntropy_nonneg hu_mono vVal hη
  exact (riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal (fun _ ↦ le_rfl)
    hξ₀_cone hξ₀_min).symm

end QuadraticEntropy

/-! ### 4. Kružkov conservation-law solutions and `n = 2` Burgers witnesses -/

section KruzkovSolutions

/-- Any constrained minimizer `ξ ∈ riemannCone` of the zero-diffusion entropy functional yields
a Kružkov conservation-law entropy solution `riemannSelfSimilarSol ... ξ`. -/
theorem isKruzkovParabolicReduction_riemannSelfSimilarSol_of_isMinOn {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ}
    (hξ : ξ ∈ riemannCone hn (fun _ ↦ (0 : ℝ)))
    (hmin : IsMinOn (riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)))
      (riemannCone hn (fun _ ↦ (0 : ℝ))) ξ) :
    IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ) := by
  have hpar := isParabolicEntropySolution_riemannSelfSimilarSol_of_isMinOn
    hu_mono vVal (fun _ ↦ le_rfl) hξ hmin
  have ha0 : pwConstA uNode (fun _ ↦ (0 : ℝ)) =ᵐ[volume] 0 :=
    Filter.EventuallyEq.of_eq (funext fun u ↦ by simp [pwConstA_def])
  exact (isParabolicEntropySolution_iff_isKruzkovParabolicReduction ha0).mp hpar

/-- Any minimizer of `quadraticRiemannEntropy` on the monotone cone yields a Kružkov
conservation-law entropy solution. -/
theorem isKruzkovParabolicReduction_of_isMinOn_quadratic {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {η₀ : Fin n → ℝ} (hη₀ : η₀ ∈ {η : Fin n → ℝ | Monotone η})
    (hmin : IsMinOn (quadraticRiemannEntropy uNode vVal)
      {η : Fin n → ℝ | Monotone η} η₀) :
    IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ))
        (η₀ ∘ finCongr (riemannDim_of_nonpos hn (le_refl (0 : ℝ))))) := by
  let e := finCongr (riemannDim_of_eq_zero hn)
  have hξ : η₀ ∘ e ∈ riemannCone hn (fun _ ↦ (0 : ℝ)) := by
    rw [mem_riemannCone_iff_monotone (fun _ ↦ le_rfl)]
    intro i j hij; exact hη₀ (by simpa [e] using hij)
  have hξ_min : IsMinOn (riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)))
      (riemannCone hn (fun _ ↦ (0 : ℝ))) (η₀ ∘ e) := by
    intro ξ hξ'
    have hη : ξ ∘ e.symm ∈ {η : Fin n → ℝ | Monotone η} := fun i j hij ↦
      ((mem_riemannCone_iff_monotone (fun _ ↦ le_rfl) ξ).mp hξ') (by simpa [e] using hij)
    have hle : quadraticRiemannEntropy uNode vVal η₀ ≤
        quadraticRiemannEntropy uNode vVal (ξ ∘ e.symm) := hmin hη
    rw [riemannEntropy_zero_eq_quadraticRiemannEntropy]
    have heq : (ξ ∘ e.symm) ∘ e = ξ := by ext i; simp [e]
    rwa [← riemannEntropy_zero_eq_quadraticRiemannEntropy hn uNode vVal (ξ ∘ e.symm), heq] at hle
  exact isKruzkovParabolicReduction_riemannSelfSimilarSol_of_isMinOn hu_mono vVal hξ hξ_min

/-- Unconditional variational existence: for every strictly increasing nodal profile `uNode` and
velocity table `vVal`, the unique minimizer `riemannEntropyMinimizer` produces a Kružkov
conservation-law entropy solution. -/
theorem kruzkovParabolicReduction_minimizer {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) :
    IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ))
        (riemannEntropyMinimizer hn uNode vVal (fun _ ↦ (0 : ℝ)))) :=
  isKruzkovParabolicReduction_riemannSelfSimilarSol_of_isMinOn hu_mono vVal
    (riemannEntropyMinimizer_mem_riemannCone hu_mono vVal fun _ ↦ le_rfl)
    (isMinOn_riemannEntropyMinimizer hu_mono vVal fun _ ↦ le_rfl)

/-- Forward implication of Theorem 1 in the conservation-law limit (`a = 0`,
Remark 2 `\label{rem2}`): if `riemannSelfSimilarSol` is a Kružkov entropy solution, then `ξ`
minimizes `riemannEntropy` over `riemannCone`. -/
theorem isMinOn_of_isKruzkovParabolicReduction_riemannSelfSimilarSol {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ}
    (hξ : ξ ∈ riemannCone hn (fun _ ↦ (0 : ℝ)))
    (hsol : IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ)) :
    IsMinOn (riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)))
      (riemannCone hn (fun _ ↦ (0 : ℝ))) ξ := by
  have ha0 : pwConstA uNode (fun _ ↦ (0 : ℝ)) =ᵐ[volume] 0 :=
    Filter.EventuallyEq.of_eq (funext fun u ↦ by simp [pwConstA_def])
  have hpar := (isParabolicEntropySolution_iff_isKruzkovParabolicReduction ha0).mpr hsol
  exact isMinOn_of_isParabolicEntropySolution_riemannSelfSimilarSol
    hu_mono vVal (fun _ ↦ le_rfl) hξ hpar

/-- Variational equivalence (`\label{rem2}` + `\label{th1}`) in the conservation-law limit
`a = 0`: `riemannSelfSimilarSol` is a Kružkov entropy solution if and only if `ξ` minimizes
`riemannEntropy` over `riemannCone`. -/
theorem isKruzkovParabolicReduction_riemannSelfSimilarSol_iff_isMinOn {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ}
    (hξ : ξ ∈ riemannCone hn (fun _ ↦ (0 : ℝ))) :
    IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
        (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ) ↔
      IsMinOn (riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)))
        (riemannCone hn (fun _ ↦ (0 : ℝ))) ξ :=
  ⟨isMinOn_of_isKruzkovParabolicReduction_riemannSelfSimilarSol hu_mono vVal hξ,
    isKruzkovParabolicReduction_riemannSelfSimilarSol_of_isMinOn hu_mono vVal hξ⟩

/-- Quadratic variational equivalence on `Fin n → ℝ`: the piecewise-constant
profile determined by a monotone vector `η₀ : Fin n → ℝ` is a Kružkov entropy solution if and only
if `η₀` minimizes `quadraticRiemannEntropy` on `{η : Fin n → ℝ | Monotone η}`. -/
theorem isKruzkovParabolicReduction_iff_isMinOn_quadratic {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {η₀ : Fin n → ℝ} (hη₀ : η₀ ∈ {η : Fin n → ℝ | Monotone η}) :
    IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
        (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ))
          (η₀ ∘ finCongr (riemannDim_of_nonpos hn (le_refl (0 : ℝ))))) ↔
      IsMinOn (quadraticRiemannEntropy uNode vVal) {η : Fin n → ℝ | Monotone η} η₀ := by
  refine ⟨fun hsol η hη ↦ ?_, isKruzkovParabolicReduction_of_isMinOn_quadratic hu_mono vVal hη₀⟩
  let e := finCongr (riemannDim_of_eq_zero hn)
  have hξ₀ : η₀ ∘ e ∈ riemannCone hn (fun _ ↦ (0 : ℝ)) := by
    rw [mem_riemannCone_iff_monotone (fun _ ↦ le_rfl)]
    intro i j hij; exact hη₀ (by simpa [e] using hij)
  have hξ : η ∘ e ∈ riemannCone hn (fun _ ↦ (0 : ℝ)) := by
    rw [mem_riemannCone_iff_monotone (fun _ ↦ le_rfl)]
    intro i j hij; exact hη (by simpa [e] using hij)
  have hmin : riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)) (η₀ ∘ e) ≤
      riemannEntropy hn uNode vVal (fun _ ↦ (0 : ℝ)) (η ∘ e) :=
    isMinOn_of_isKruzkovParabolicReduction_riemannSelfSimilarSol hu_mono vVal hξ₀ hsol hξ
  change quadraticRiemannEntropy uNode vVal η₀ ≤ quadraticRiemannEntropy uNode vVal η
  rwa [← riemannEntropy_zero_eq_quadraticRiemannEntropy hn uNode vVal η₀,
    ← riemannEntropy_zero_eq_quadraticRiemannEntropy hn uNode vVal η]

/-- Uniqueness of the break vector in the conservation-law limit: any `ξ ∈ riemannCone` yielding
a Kružkov entropy solution equals `riemannEntropyMinimizer`. -/
theorem eq_riemannEntropyMinimizer_of_isKruzkovParabolicReduction {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ)
    {ξ : Fin (riemannDim hn (fun _ ↦ (0 : ℝ))) → ℝ}
    (hξ : ξ ∈ riemannCone hn (fun _ ↦ (0 : ℝ)))
    (hsol : IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
      (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ)) :
    ξ = riemannEntropyMinimizer hn uNode vVal (fun _ ↦ (0 : ℝ)) :=
  riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal (fun _ ↦ le_rfl) hξ
    (isMinOn_of_isKruzkovParabolicReduction_riemannSelfSimilarSol hu_mono vVal hξ hsol)

/-- Existence and uniqueness of the self-similar Kružkov entropy solution within `riemannCone`
(Remark 2 `\label{rem2}` + Theorem 1 `\label{th1}`). -/
theorem existsUnique_riemannSelfSimilarSol_isKruzkovParabolicReduction {n : ℕ} {hn : 0 < n}
    {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) :
    ∃! ξ ∈ riemannCone hn (fun _ ↦ (0 : ℝ)),
      IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
        (riemannSelfSimilarSol hn uNode vVal (fun _ ↦ (0 : ℝ)) ξ) :=
  ⟨riemannEntropyMinimizer hn uNode vVal (fun _ ↦ (0 : ℝ)),
    ⟨riemannEntropyMinimizer_mem_riemannCone hu_mono vVal (fun _ ↦ le_rfl),
      kruzkovParabolicReduction_minimizer hu_mono vVal⟩,
    fun _ ⟨hξ, hsol⟩ ↦
      eq_riemannEntropyMinimizer_of_isKruzkovParabolicReduction hu_mono vVal hξ hsol⟩

/-- Two-piece Burgers shock witness (`n = 2`): for `uNode = ![0, 1, 2]`, `vVal = ![1, -1]`, and
zero diffusion, the two breakpoints collapse to `ξ₀ = 0` (stationary shock at speed `0`),
yielding a Kružkov conservation-law entropy solution taking value `0` on `x < 0` and `2` on
`x > 0` (`t > 0`). -/
theorem burgers_shock_n2_kruzkov_witness :
    let uNode : Fin 3 → ℝ := ![0, 1, 2]
    let vVal : Fin 2 → ℝ := ![1, -1]
    let aVal : Fin 2 → ℝ := fun _ ↦ (0 : ℝ)
    let hn : 0 < (2 : ℕ) := by decide
    let ξ₀ := riemannEntropyMinimizer hn uNode vVal aVal
    (∀ h0 : 0 < riemannDim hn aVal, ξ₀ ⟨0, h0⟩ = 0) ∧
      (∀ h1 : 1 < riemannDim hn aVal, ξ₀ ⟨1, h1⟩ = 0) ∧
      IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ₀) ∧
      (∀ p ∈ upperHalfPlanePi, p.2 < 0 →
        riemannSelfSimilarSol hn uNode vVal aVal ξ₀ p = 0) ∧
      (∀ p ∈ upperHalfPlanePi, 0 < p.2 →
        riemannSelfSimilarSol hn uNode vVal aVal ξ₀ p = 2) := by
  intro uNode vVal aVal hn ξ₀
  have hu_mono : StrictMono uNode := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [uNode] at hij ⊢
  have hξ_cone : (0 : Fin (riemannDim hn aVal) → ℝ) ∈ riemannCone hn aVal := by
    rw [mem_riemannCone_iff_monotone (fun _ ↦ le_rfl)]; exact fun _ _ _ ↦ le_rfl
  have hmin : IsMinOn (riemannEntropy hn uNode vVal aVal) (riemannCone hn aVal) 0 := by
    intro η hη
    let e := finCongr (riemannDim_of_eq_zero hn)
    have hη_mono : Monotone (η ∘ e.symm) := fun i j hij ↦
      ((mem_riemannCone_iff_monotone (fun _ ↦ le_rfl) η).mp hη) (by simpa [e] using hij)
    have hle : (η ∘ e.symm) 0 ≤ (η ∘ e.symm) 1 := hη_mono (Fin.mk_le_mk.mpr zero_le_one)
    have heq0 : (0 : Fin (riemannDim hn aVal) → ℝ) = (0 : Fin 2 → ℝ) ∘ e := rfl
    have heqη : (η ∘ e.symm) ∘ e = η := by ext i; simp [e]
    change riemannEntropy hn uNode vVal (fun _ ↦ 0) 0 ≤
      riemannEntropy hn uNode vVal (fun _ ↦ 0) η
    rw [heq0, ← heqη, riemannEntropy_zero_eq_quadraticRiemannEntropy,
      riemannEntropy_zero_eq_quadraticRiemannEntropy, quadraticRiemannEntropy_apply,
      quadraticRiemannEntropy_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [uNode, vVal]
    nlinarith [sq_nonneg (η (e.symm 0)), sq_nonneg (η (e.symm 1)),
      show η (e.symm 0) ≤ η (e.symm 1) from hle]
  have hξ₀_eq : ξ₀ = 0 :=
    (riemannEntropyMinimizer_eq_of_isMinOn hu_mono vVal (fun _ ↦ le_rfl) hξ_cone hmin).symm
  have hξ₀_mono : Monotone ξ₀ := by rw [hξ₀_eq]; exact fun _ _ _ ↦ le_rfl
  refine ⟨fun h0 ↦ by simp [hξ₀_eq], fun h1 ↦ by simp [hξ₀_eq],
    kruzkovParabolicReduction_minimizer hu_mono vVal, fun p hp hx ↦ ?_, fun p hp hx ↦ ?_⟩
  · have hlt := riemannSelfSimilarSol_of_zero_lt uNode vVal hξ₀_mono hp
      (by simpa [hξ₀_eq] using hx)
    simpa [uNode] using hlt
  · have hgt := riemannSelfSimilarSol_of_zero_gt uNode vVal hξ₀_mono hp
      (by simpa [hξ₀_eq] using hx)
    simpa [uNode] using hgt

/-- Two-piece Burgers rarefaction witness (`n = 2`): for `uNode = ![0, 1, 2]`, `vVal = ![-1, 1]`,
and zero diffusion, `vVal` is strictly increasing so `ξ₀` equals `![-1, 1]` modulo `Fin.cast`,
lies in `riemannOpenCone`, yields a Kružkov conservation-law entropy solution, and exhibits the
three-state rarefaction fan (`0` on `x < -t`, `1` on `-t < x < t`, `2` on `t < x` for `t > 0`).
-/
theorem burgers_rarefaction_n2_kruzkov_witness :
    let uNode : Fin 3 → ℝ := ![0, 1, 2]
    let vVal : Fin 2 → ℝ := ![-1, 1]
    let aVal : Fin 2 → ℝ := fun _ ↦ (0 : ℝ)
    let hn : 0 < (2 : ℕ) := by decide
    let ξ₀ := riemannEntropyMinimizer hn uNode vVal aVal
    (∀ (hd : riemannDim hn aVal = 2), ξ₀ = ![-1, 1] ∘ Fin.cast hd) ∧
      ξ₀ ∈ riemannOpenCone hn aVal ∧
      IsKruzkovParabolicReduction (pwConstV uNode vVal) (riemannInit uNode)
        (riemannSelfSimilarSol hn uNode vVal aVal ξ₀) ∧
      (∀ p ∈ upperHalfPlanePi, p.2 < -p.1 →
        riemannSelfSimilarSol hn uNode vVal aVal ξ₀ p = 0) ∧
      (∀ p ∈ upperHalfPlanePi, -p.1 < p.2 → p.2 < p.1 →
        riemannSelfSimilarSol hn uNode vVal aVal ξ₀ p = 1) ∧
      (∀ p ∈ upperHalfPlanePi, p.1 < p.2 →
        riemannSelfSimilarSol hn uNode vVal aVal ξ₀ p = 2) := by
  intro uNode vVal aVal hn ξ₀
  have hu_mono : StrictMono uNode := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [uNode] at hij ⊢
  have hv_mono : Monotone vVal := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [vVal] at hij ⊢
  have hξ₀_eq : ξ₀ = vVal ∘ finCongr (riemannDim_of_eq_zero hn) :=
    riemannEntropyMinimizer_zero_of_monotone hu_mono hv_mono
  have hξ₀_open : ξ₀ ∈ riemannOpenCone hn aVal := by
    rw [mem_riemannOpenCone_iff]
    intro i j hij
    have hi : i.val < 2 := i.isLt.trans_eq (riemannDim_of_eq_zero hn)
    have hj : j.val < 2 := j.isLt.trans_eq (riemannDim_of_eq_zero hn)
    have hlt : i.val < j.val := hij
    have hi0 : i.val = 0 := by omega
    have hj1 : j.val = 1 := by omega
    have hi_eq : finCongr (riemannDim_of_eq_zero hn) i = 0 := Fin.ext hi0
    have hj_eq : finCongr (riemannDim_of_eq_zero hn) j = 1 := Fin.ext hj1
    rw [hξ₀_eq, Function.comp_apply, Function.comp_apply, hi_eq, hj_eq]
    simp only [vVal, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hξ₀_mono : Monotone ξ₀ :=
    ((mem_riemannOpenCone_iff hn aVal ξ₀).mp hξ₀_open).monotone
  refine ⟨fun hd ↦ by rw [hξ₀_eq]; rfl, hξ₀_open,
    kruzkovParabolicReduction_minimizer hu_mono vVal,
    fun p hp hx ↦ ?_, fun p hp hx1 hx2 ↦ ?_, fun p hp hx ↦ ?_⟩
  · have hlt := riemannSelfSimilarSol_of_zero_lt uNode vVal hξ₀_mono hp
      (by simpa [hξ₀_eq, vVal] using hx)
    simpa [uNode] using hlt
  · have hmid := riemannSelfSimilarSol_of_zero_between uNode vVal hξ₀_mono (k := 0) (by decide) hp
      (by simpa [hξ₀_eq, vVal] using hx1) (by simpa [hξ₀_eq, vVal] using hx2)
    simpa [uNode] using hmid
  · have hgt := riemannSelfSimilarSol_of_zero_gt uNode vVal hξ₀_mono hp
      (by simpa [hξ₀_eq, vVal] using hx)
    simpa [uNode] using hgt

end KruzkovSolutions

end Papers.arxiv_2301_13292
