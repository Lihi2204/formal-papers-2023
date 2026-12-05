module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.WFDuality

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Spatially Rescaled Moran Generator and Wright–Fisher Taylor Limit

Formalization of the spatially rescaled $K$-type Moran generator $\mathcal{C}_{|\mathbf{n}|}$ on
`EuclideanSpace ℝ (Fin K)`, its exact identity
$\frac{1}{2} |\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) =
(\mathcal{B}(m \mapsto f(x_m)))(\mathbf{n})$, the quantitative $O(|\mathbf{n}|^{-1})$ Taylor bound
for $C^3$ observables, the uniform $C^2$ limit $\frac{1}{2} |\mathbf{n}|^2
\mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) \to \mathcal{A} f(x_{\mathbf{n}})$, and the
$2 \mathcal{A} f$ limit without the $\frac{1}{2}$ factor, from Guillaume Kon Kam King, Andrea
Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete dual processes*
(`arXiv:2310.00599`, Section 5), proved under standard Lean axioms.

## Main declarations

* `rescaledMoranPoint`, `rescaledMoranGenerator`: normalized simplex grid point $x_{\mathbf{n}} =
  \mathbf{n}/|\mathbf{n}|$ and spatially rescaled Moran generator $\mathcal{C}_{|\mathbf{n}|}$.
* `rescaledMoranGenerator_eq_moranGenerator`: exact algebraic bridge $\frac{1}{2}|\mathbf{n}|^2
  \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) = \mathcal{B}(m \mapsto f(x_m))(\mathbf{n})$.
* `exists_rescaledMoranGenerator_taylor_bound`: quantitative $O(|\mathbf{n}|^{-1})$ remainder bound
  for $C^3(\mathbb{R}^K)$ observables.
* `tendsto_rescaledMoranGenerator_sub_wfGenerator`, `rescaledMoranGenerator_unscaled_limit_gap`:
  uniform $C^2$ convergence to $\mathcal{A} f$ with the $\frac{1}{2}$ prefactor and to
  $2 \mathcal{A} f$ without it.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Section 5, L911–914):
  rescaled Moran generator $\mathcal{C}_{|\mathbf{n}|}$ and Taylor limit.

## Formalization Notes

In L911–914, the display for $\mathcal{C}_{|\mathbf{n}|}$ omits the $\frac{1}{2}$ prefactor present
in `\eqref{moran generator}` (L835–837) and `\eqref{WF generator}` (L812–813), yet states
$|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f = \mathcal{A} f + O(|\mathbf{n}|^{-1})$. Since
$|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) = 2 \mathcal{B}(m \mapsto f(x_m))
(\mathbf{n})$, $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f \to 2 \mathcal{A} f$
(`rescaledMoranGenerator_unscaled_limit_gap`), while $\frac{1}{2}|\mathbf{n}|^2
\mathcal{C}_{|\mathbf{n}|} f = \mathcal{A} f + O(|\mathbf{n}|^{-1})$ on $C^3$ and $o(1)$ on $C^2$.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_00599

/-! ### Rescaled Moran generator and Wright–Fisher Taylor approximation -/

section RescaledMoranAndTaylor

/-- Normalized simplex frequency point $x_{\mathbf{n}} = \mathbf{n} / |\mathbf{n}| \in \Delta_K$
for $\mathbf{n} \in \mathbb{Z}_+^K$. -/
def rescaledMoranPoint {K : ℕ} (n : MultiIndex K) : EuclideanSpace ℝ (Fin K) :=
  (EuclideanSpace.equiv (Fin K) ℝ).symm fun i ↦ (n i : ℝ) / (multiIndexTotal n : ℝ)

/-- Definitional equality for `rescaledMoranPoint`. -/
lemma rescaledMoranPoint_def {K : ℕ} (n : MultiIndex K) : rescaledMoranPoint n =
    (EuclideanSpace.equiv (Fin K) ℝ).symm fun i ↦ (n i : ℝ) / (multiIndexTotal n : ℝ) := by rfl

/-- Coordinatewise evaluation of `rescaledMoranPoint`. -/
@[simp, grind =] lemma rescaledMoranPoint_apply {K : ℕ} (n : MultiIndex K) (i : Fin K) :
    rescaledMoranPoint n i = (n i : ℝ) / (multiIndexTotal n : ℝ) := by
  rw [rescaledMoranPoint_def, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv,
    PiLp.toLp_apply]

/-- Every nonzero population count vector maps into `wfSimplex K` under `rescaledMoranPoint`. -/
lemma rescaledMoranPoint_mem_wfSimplex {K : ℕ} {n : MultiIndex K} (hn : 1 ≤ multiIndexTotal n) :
    rescaledMoranPoint n ∈ wfSimplex K := by
  rw [mem_wfSimplex_iff]; refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp_rw [rescaledMoranPoint_apply, ← Finset.sum_div, ← Nat.cast_sum, ← multiIndexTotal_apply]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- Spatial step identity for `moranStep` when `1 ≤ n i` and `j ≠ i`. -/
lemma rescaledMoranPoint_moranStep {K : ℕ} {n : MultiIndex K} {i j : Fin K}
    (hi : 1 ≤ n i) (hij : j ≠ i) : rescaledMoranPoint (moranStep n i j) = rescaledMoranPoint n -
      EuclideanSpace.single i (1 / (multiIndexTotal n : ℝ)) +
        EuclideanSpace.single j (1 / (multiIndexTotal n : ℝ)) := by
  have htot : multiIndexTotal (moranStep n i j) = multiIndexTotal n :=
    multiIndexTotal_moranStep hi j
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, rescaledMoranPoint_apply, htot]
  rcases eq_or_ne k i with rfl | hki
  · have hni : ((n k - 1 : ℕ) : ℝ) = (n k : ℝ) - 1 := by rw [Nat.cast_sub hi, Nat.cast_one]
    simp only [moranStep_apply, Function.update_of_ne hij.symm, Function.update_self, hni,
      ite_true, hij.symm, ite_false]; ring
  · rcases eq_or_ne k j with rfl | hkj
    · simp only [moranStep_apply, Function.update_self, Function.update_of_ne hki, hki,
        ite_false, ite_true, Nat.cast_add, Nat.cast_one]; ring
    · simp only [moranStep_apply, Function.update_of_ne hkj, Function.update_of_ne hki,
        hki, hkj, ite_false]; ring

/-- Spatially rescaled Moran generator $\mathcal{C}_{|\mathbf{n}|}$ on `EuclideanSpace ℝ (Fin K)`.
-/
def rescaledMoranGenerator {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  let N : ℝ := (multiIndexTotal n : ℝ)
  ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((n i : ℝ) / N) * ((α j + n j) / N) *
    (f (x - EuclideanSpace.single i (1 / N) + EuclideanSpace.single j (1 / N)) - f x)

/-- Definitional equality for `rescaledMoranGenerator`. -/
lemma rescaledMoranGenerator_def {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) : rescaledMoranGenerator α n f = fun x ↦
      let N : ℝ := (multiIndexTotal n : ℝ)
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((n i : ℝ) / N) * ((α j + n j) / N) *
        (f (x - EuclideanSpace.single i (1 / N) + EuclideanSpace.single j (1 / N)) - f x) := by rfl

/-- Pointwise evaluation of `rescaledMoranGenerator`. -/
@[simp, grind =] lemma rescaledMoranGenerator_apply {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    (f : EuclideanSpace ℝ (Fin K) → ℝ) (x : EuclideanSpace ℝ (Fin K)) :
    rescaledMoranGenerator α n f x = let N : ℝ := (multiIndexTotal n : ℝ)
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((n i : ℝ) / N) * ((α j + n j) / N) *
        (f (x - EuclideanSpace.single i (1 / N) + EuclideanSpace.single j (1 / N)) - f x) := by rfl

/-- Exact bridge between `rescaledMoranGenerator` and `moranGenerator` at $x_{\mathbf{n}}$
whenever $|\mathbf{n}| \ge 1$. -/
theorem rescaledMoranGenerator_eq_moranGenerator {K : ℕ} (α : Fin K → ℝ) {n : MultiIndex K}
    (hn : 1 ≤ multiIndexTotal n) (f : EuclideanSpace ℝ (Fin K) → ℝ) :
    (1 / 2 : ℝ) * (multiIndexTotal n : ℝ) ^ 2 *
        rescaledMoranGenerator α n f (rescaledMoranPoint n) =
      moranGenerator α (fun m ↦ f (rescaledMoranPoint m)) n := by
  have hN_ne : (multiIndexTotal n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rescaledMoranGenerator_apply, moranGenerator_apply]
  dsimp only; rw [mul_assoc, Finset.mul_sum]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Nat.eq_zero_or_pos (n i) with hi0 | hipos
  · simp [hi0]
  · rw [rescaledMoranPoint_moranStep hipos (Finset.ne_of_mem_erase hj)]; field_simp [hN_ne]

private lemma moran_diff_sum {K : ℕ} (N : ℝ) (i j : Fin K) (φ : Fin K → ℝ) :
    (∑ p : Fin K, (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) * φ p) =
      (φ j - φ i) / N := by
  have h : ∀ p : Fin K,
      (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) * φ p =
      (if p = j then φ j / N else 0) - (if p = i then φ i / N else 0) := fun p ↦ by
    simp only [Pi.sub_apply, Pi.single_apply]; split_ifs with hpj hpi <;> simp_all <;> ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma coordPartial_eq_fderiv_single {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (i : Fin K) (y : Fin K → ℝ) :
    coordPartial i g y = fderiv ℝ g y (Pi.single i 1) := by
  rw [coordPartial_apply, (hg y).lineDeriv_eq_fderiv]

private lemma contDiff_coordPartial_fin {K : ℕ} {m : WithTop ℕ∞} {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ (m + 1) g) (i : Fin K) : ContDiff ℝ m (coordPartial i g) := by
  have hfun : coordPartial i g = fun y ↦ fderiv ℝ g y (Pi.single i 1) :=
    funext fun y ↦ coordPartial_eq_fderiv_single (hg.differentiable (by simp)) i y
  rw [hfun]; exact (hg.fderiv_right le_rfl).clm_apply contDiff_const

private lemma coordPartial_symm {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (y : Fin K → ℝ) (p r : Fin K) :
    coordPartial r (coordPartial p g) y = coordPartial p (coordPartial r g) y := by
  have hd_p := (contDiff_coordPartial_fin (m := 1) hg p).differentiable one_ne_zero
  have hd_r := (contDiff_coordPartial_fin (m := 1) hg r).differentiable one_ne_zero
  have hfun : ∀ q : Fin K, coordPartial q g = fun z ↦ fderiv ℝ g z (Pi.single q 1) :=
    fun q ↦ funext fun z ↦ coordPartial_eq_fderiv_single (hg.differentiable two_ne_zero) q z
  have hclm : ∀ q : Fin K, HasFDerivAt (fun z ↦ fderiv ℝ g z (Pi.single q 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single q 1 : Fin K → ℝ)).comp
        (fderiv ℝ (fderiv ℝ g) y)) y := fun q ↦
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single q 1 : Fin K → ℝ)).hasFDerivAt.comp y
      (((hg.fderiv_right le_rfl).differentiable one_ne_zero) y).hasFDerivAt
  rw [coordPartial_eq_fderiv_single hd_p, coordPartial_eq_fderiv_single hd_r,
    hfun p, hfun r, (hclm p).fderiv, (hclm r).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma line_hasDerivAt {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (y v : Fin K → ℝ) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ g (y + t • v))
      (∑ i : Fin K, v i * coordPartial i g (y + s • v)) s := by
  have haff : HasDerivAt (fun t : ℝ ↦ y + t • v) v s := by
    have h : HasDerivAt (fun t : ℝ ↦ y + t • v) (0 + (1 : ℝ) • v) s :=
      (hasDerivAt_const s y).fun_add ((hasDerivAt_id s).smul_const v)
    simpa only [zero_add, one_smul] using h
  have hv : v = ∑ i : Fin K, v i • (Pi.single i 1 : Fin K → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ((hg (y + s • v)).hasFDerivAt.comp_hasDerivAt s haff).congr_deriv ?_
  calc fderiv ℝ g (y + s • v) v
      = fderiv ℝ g (y + s • v) (∑ i : Fin K, v i • (Pi.single i 1 : Fin K → ℝ)) :=
          congrArg (fderiv ℝ g (y + s • v)) hv
    _ = ∑ i : Fin K, v i * coordPartial i g (y + s • v) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, smul_eq_mul, coordPartial_eq_fderiv_single hg i (y + s • v)]

private lemma line_deriv_eq {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (y v : Fin K → ℝ) :
    deriv (fun t : ℝ ↦ g (y + t • v)) = fun s ↦ ∑ i : Fin K, v i * coordPartial i g (y + s • v) :=
  funext fun s ↦ (line_hasDerivAt hg y v s).deriv

private lemma line_iteratedDeriv_two {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (y v : Fin K → ℝ) : iteratedDeriv 2 (fun t : ℝ ↦ g (y + t • v)) = fun s ↦
      ∑ i : Fin K, ∑ j : Fin K, v i * v j * coordPartial j (coordPartial i g) (y + s • v) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, line_deriv_eq (hg.differentiable two_ne_zero)]
  ext s; refine HasDerivAt.deriv (HasDerivAt.fun_sum fun i _ ↦ ?_)
  have h1 := (line_hasDerivAt ((contDiff_coordPartial_fin (m := 1) hg i).differentiable
    one_ne_zero) y v s).const_mul (v i)
  rw [Finset.mul_sum] at h1; exact h1.congr_deriv (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma line_iteratedDeriv_three {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ 3 g)
    (y v : Fin K → ℝ) : iteratedDeriv 3 (fun t : ℝ ↦ g (y + t • v)) =
      fun s ↦ ∑ i : Fin K, ∑ j : Fin K, ∑ r : Fin K,
        v i * v j * v r * coordPartial r (coordPartial j (coordPartial i g)) (y + s • v) := by
  rw [iteratedDeriv_succ, line_iteratedDeriv_two (hg.of_le (by norm_num))]
  ext s; refine HasDerivAt.deriv (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_)
  have h1 := (line_hasDerivAt ((contDiff_coordPartial_fin (m := 1)
    (contDiff_coordPartial_fin (m := 2) hg i) j).differentiable one_ne_zero) y v s).const_mul
    (v i * v j)
  rw [Finset.mul_sum] at h1; exact h1.congr_deriv (Finset.sum_congr rfl fun r _ ↦ by ring)

private lemma line_taylor2_diff_bound_of_C2 {K : ℕ} {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (y v : Fin K → ℝ) {η M : ℝ}
    (hη : ∀ p r : Fin K, ∀ s ∈ uIoo (0 : ℝ) 1,
      |coordPartial r (coordPartial p g) (y + s • v) - coordPartial r (coordPartial p g) y| ≤ η)
    (hv_bd : ∀ p : Fin K, |v p| ≤ M) :
    |g (y + v) - (g y + (∑ p : Fin K, v p * coordPartial p g y) +
      (1 / 2 : ℝ) * ∑ p : Fin K, ∑ r : Fin K, v p * v r * coordPartial r (coordPartial p g) y)| ≤
      (K : ℝ) ^ 2 * M ^ 2 * η / 2 := by
  let c2 : ℝ := ∑ p : Fin K, ∑ r : Fin K, v p * v r * coordPartial r (coordPartial p g) y
  let ψ : ℝ → ℝ := fun t ↦ g (y + t • v) - (1 / 2 : ℝ) * c2 * t ^ 2
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ g (y + t • v)) :=
    hg.comp (contDiff_const.add ((contDiff_id (𝕜 := ℝ)).smul contDiff_const))
  have hψ_cd : ContDiff ℝ 2 ψ := hline.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hψ_d1 : deriv ψ = fun t ↦ deriv (fun u ↦ g (y + u • v)) t - c2 * t := by
    ext t; have hq : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * c2 * u ^ 2) (c2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * c2)) using 1; ring
    exact ((hline.differentiable two_ne_zero t).hasDerivAt.sub hq).deriv
  have hbd2 : ∀ s ∈ uIoo (0 : ℝ) 1, |iteratedDeriv 2 ψ s| ≤ (K : ℝ) ^ 2 * M ^ 2 * η := fun s hs ↦ by
    have hd1 : HasDerivAt (deriv (fun u ↦ g (y + u • v)))
        (iteratedDeriv 2 (fun u ↦ g (y + u • v)) s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hasDerivAt_deriv_iff]
      exact ((hline.iterate_deriv' 1 1).differentiable one_ne_zero) s
    have h_eq : iteratedDeriv 2 ψ s = ∑ p : Fin K, ∑ r : Fin K, v p * v r *
        (coordPartial r (coordPartial p g) (y + s • v) - coordPartial r (coordPartial p g) y) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hψ_d1,
        (hd1.fun_sub (by simpa using (hasDerivAt_id s).const_mul c2)).deriv,
        congrFun (line_iteratedDeriv_two hg y v) s]
      dsimp [c2]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin K ↦
        ∑ _ : Fin K, M ^ 2 * η) fun p _ ↦ Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)))
    rw [abs_mul, abs_mul]; have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hv_bd p)
    exact mul_le_mul (by simpa [sq] using mul_le_mul (hv_bd p) (hv_bd r) (abs_nonneg _) hM0)
      (hη p r s hs) (abs_nonneg _) (by positivity)
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 1) (x₀ := 0) (x := 1)
    (fun t _ ↦ hψ_cd.contDiffAt) hbd2
  have hpoly : taylorWithinEval ψ 1 univ 0 1 = g y + ∑ p : Fin K, v p * coordPartial p g y := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, sub_zero, pow_one, mul_one,
      smul_eq_mul, zero_add]
    rw [hψ_d1, line_deriv_eq (hg.differentiable two_ne_zero)]; simp [ψ, zero_smul, add_zero]
  rw [show ψ 1 = g (y + v) - (1 / 2 : ℝ) * c2 by simp [ψ], hpoly] at hrem
  simp only [sub_zero, abs_one, one_pow, mul_one] at hrem
  exact hrem.trans_eq' (by dsimp [c2]; ring_nf)

private lemma simplex_pi_norm_le_one {K : ℕ} {x : EuclideanSpace ℝ (Fin K)}
    (hx : x ∈ wfSimplex K) : ‖EuclideanSpace.equiv (Fin K) ℝ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    change |x i| ≤ 1; rw [abs_of_nonneg ((mem_wfSimplex_iff.mp hx).1 i)]
    exact wfSimplex_coord_le_one hx i

private lemma moran_step_pi_norm_le_two {K : ℕ} {N : ℝ} (hN : 1 ≤ N) (i j : Fin K) :
    ‖((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N)‖ ≤ 2 / N :=
  (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_two (by linarith))).mpr fun k ↦ by
    simp only [Pi.div_apply, Pi.sub_apply, Pi.single_apply, Real.norm_eq_abs, abs_div,
      abs_of_pos (by linarith : 0 < N)]
    refine div_le_div_of_nonneg_right ?_ (by linarith); split_ifs <;> norm_num

private lemma sum_univ_erase_swap {K : ℕ} (F : Fin K → Fin K → ℝ) :
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, F i j := by
  have h1 : ∀ a : Fin K, ∀ f : Fin K → ℝ,
      ∑ b ∈ Finset.univ.erase a, f b = ∑ b : Fin K, if b = a then 0 else f b := fun a f ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    exact Finset.sum_congr rfl fun b hb ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hb)).symm
  calc (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, F i j)
      = ∑ i : Fin K, ∑ j : Fin K, if j = i then 0 else F i j :=
          Finset.sum_congr rfl fun i _ ↦ h1 i (F i ·)
    _ = ∑ j : Fin K, ∑ i : Fin K, if j = i then 0 else F i j := Finset.sum_comm
    _ = ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, F i j := Finset.sum_congr rfl fun j _ ↦ by
          rw [h1 j (fun i ↦ F i j)]; exact Finset.sum_congr rfl fun i _ ↦ by
            by_cases h : j = i <;> [simp [h]; simp [h, Ne.symm h]]

private lemma rescaledMoran_firstOrder_sum {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    {g : (Fin K → ℝ) → ℝ} (hn : 1 ≤ multiIndexTotal n) :
    let N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
    (1 / 2 : ℝ) * N ^ 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * ((α j + n j) / N) *
      ∑ p : Fin K, (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
        coordPartial p g y) = ∑ p : Fin K, wfDrift α y p * coordPartial p g y := by
  dsimp only; set N : ℝ := (multiIndexTotal n : ℝ); set y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy_n : ∀ k : Fin K, (n k : ℝ) = N * y k := fun k ↦ by dsimp [y]; field_simp [hN_ne]
  have hrew : ∀ i j : Fin K, y i * ((α j + n j) / N) * (∑ p : Fin K,
      (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) * coordPartial p g y) =
      (1 / N ^ 2) * (y i * (α j + n j) * coordPartial j g y -
        y i * (α j + n j) * coordPartial i g y) := fun i j ↦ by
    rw [moran_diff_sum N i j (fun p ↦ coordPartial p g y)]; ring
  have hfactor : (1 / 2 : ℝ) * N ^ 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        y i * ((α j + n j) / N) * (∑ p : Fin K,
          (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
            coordPartial p g y)) = (1 / 2 : ℝ) * ((∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        y i * (α j + n j) * coordPartial j g y) -
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * (α j + n j) * coordPartial i g y) := by
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib]; field_simp [hN_ne]
  rw [hfactor]
  have h1 : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * (α j + n j) * coordPartial j g y) =
      ∑ j : Fin K, ((∑ i ∈ Finset.univ.erase j, y i) * (α j + n j)) * coordPartial j g y := by
    rw [sum_univ_erase_swap]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_mul]
  have h2 : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * (α j + n j) * coordPartial i g y) =
      ∑ i : Fin K, (y i * ((∑ j ∈ Finset.univ.erase i, α j) +
        ∑ j ∈ Finset.univ.erase i, (n j : ℝ))) * coordPartial i g y :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hy_sum : ∑ k : Fin K, y k = 1 := by
    simp only [y, ← Finset.sum_div, ← Nat.cast_sum, ← multiIndexTotal_apply]; exact div_self hN_ne
  have hep_y : ∑ i ∈ Finset.univ.erase p, y i = 1 - y p := by
    have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ p); linarith
  have hep_α : ∑ j ∈ Finset.univ.erase p, α j = (∑ k, α k) - α p := by
    have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ p); linarith
  have hep_n : ∑ j ∈ Finset.univ.erase p, (n j : ℝ) = N * (1 - y p) := by
    have := Finset.add_sum_erase Finset.univ (fun k ↦ (n k : ℝ)) (Finset.mem_univ p)
    have htot : ∑ k : Fin K, (n k : ℝ) = N := by rw [← Nat.cast_sum, ← multiIndexTotal_apply]
    rw [show ∑ j ∈ Finset.univ.erase p, (n j : ℝ) = N - (n p : ℝ) by linarith, hy_n p]; ring
  rw [hep_y, hep_α, hep_n, hy_n p, wfDrift_apply]; ring

private lemma rescaledMoran_secondOrder_diff {K : ℕ} (α : Fin K → ℝ) (n : MultiIndex K)
    {g : (Fin K → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hn : 1 ≤ multiIndexTotal n) :
    let N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
    (1 / 2 : ℝ) * N ^ 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * ((α j + n j) / N) *
      ((1 / 2 : ℝ) * ∑ p : Fin K, ∑ r : Fin K,
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) *
        coordPartial r (coordPartial p g) y)) - (1 / 2 : ℝ) *
      ∑ p : Fin K, ∑ r : Fin K, wfCovMatrix y p r * coordPartial p (coordPartial r g) y =
      (1 / 4 : ℝ) * (1 / N) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * α j *
        (coordPartial i (coordPartial i g) y + coordPartial j (coordPartial j g) y -
          2 * coordPartial i (coordPartial j g) y) := by
  dsimp only; set N : ℝ := (multiIndexTotal n : ℝ); set y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : Fin K → Fin K → ℝ := fun p r ↦ coordPartial p (coordPartial r g) y
  have hinner : ∀ i j : Fin K, (∑ p : Fin K, ∑ r : Fin K,
      (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
      (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) * D r p) =
      (1 / N ^ 2) * (D i i + D j j - 2 * D i j) := fun i j ↦ by
    have h1 : ∀ p : Fin K, (∑ r : Fin K,
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) * D r p) =
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
          ((D j p - D i p) / N) := fun p ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, moran_diff_sum N i j (fun r ↦ D r p)]
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, moran_diff_sum N i j (fun p ↦ (D j p - D i p) / N),
      show D j i = D i j from coordPartial_symm hg y i j]; ring
  have hLHS : (1 / 2 : ℝ) * N ^ 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
      y i * ((α j + n j) / N) * ((1 / 2 : ℝ) * ∑ p : Fin K, ∑ r : Fin K,
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
        (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) * D r p)) =
      (1 / 4 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (y i * y j + y i * (α j / N)) * (D i i + D j j - 2 * D i j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc (1 / 2 : ℝ) * N ^ 2 * (y i * ((α j + (n j : ℝ)) / N) * ((1 / 2 : ℝ) *
          ∑ p : Fin K, ∑ r : Fin K,
            (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
            (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) * D r p))
        = (1 / 4 : ℝ) * N ^ 2 * (y i * ((α j + (n j : ℝ)) / N) *
            ((1 / N ^ 2) * (D i i + D j j - 2 * D i j))) := by rw [hinner i j]; ring
      _ = (1 / 4 : ℝ) * ((y i * y j + y i * (α j / N)) * (D i i + D j j - 2 * D i j)) := by
            dsimp [y]; field_simp [hN_ne]; ring
  have hRHS : (1 / 2 : ℝ) * ∑ p : Fin K, ∑ r : Fin K, wfCovMatrix y p r * D p r =
      (1 / 4 : ℝ) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        (y i * y j) * (D i i + D j j - 2 * D i j) := by
    have hcov : (∑ i : Fin K, ∑ j : Fin K, wfCovMatrix y i j * D i j) =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * (D i i - D i j) := by
      have htot : ∑ k : Fin K, y k = 1 := by
        simp only [y, ← Finset.sum_div, ← Nat.cast_sum, ← multiIndexTotal_apply]
        exact div_self hN_ne
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), wfCovMatrix_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show 1 - y i = ∑ j ∈ Finset.univ.erase i, y j by
          have := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i); linarith,
        Finset.mul_sum, Finset.sum_mul]
      have hsub : (∑ x ∈ Finset.univ.erase i, wfCovMatrix y i x * D i x) =
          -∑ j ∈ Finset.univ.erase i, y i * y j * D i j := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [wfCovMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm
            (Finset.ne_of_mem_erase hj)]; ring
      rw [hsub, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * D j j) =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * D i i := by
      rw [sum_univ_erase_swap]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * (D i i - D i j)) =
        ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, (y i * y j) * (D i i + D j j - 2 * D i j) := by
      have hsub : 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * (D i i - D i j)) =
          (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * D i i) +
            (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * D j j) -
            2 * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * y j * D i j := by
        simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hswap]; ring
      rw [hsub]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcov]; linarith
  rw [hLHS, hRHS, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [D, y]; ring

private lemma wf_continuous_bound_ball3 {K : ℕ} {I : Type*} [Finite I] [Nonempty I]
    (h : I → (Fin K → ℝ) → ℝ) (hh : ∀ idx, Continuous (h idx)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ idx, ∀ y ∈ Metric.closedBall (0 : Fin K → ℝ) 3, |h idx y| ≤ M := by
  let _ := Fintype.ofFinite I
  have hb : ∀ idx : I, ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : Fin K → ℝ) 3, |h idx y| ≤ C :=
    fun idx ↦ by simpa only [Real.norm_eq_abs] using
      (isCompact_closedBall (0 : Fin K → ℝ) 3).exists_bound_of_continuousOn (hh idx).continuousOn
  choose C hC using hb
  exact ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, fun idx y hy ↦
    (hC idx y hy).trans ((Finset.le_sup' C (Finset.mem_univ idx)).trans (le_max_right _ _))⟩

private lemma wf_second_partials_bounded {K : ℕ} [NeZero K] {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) : ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ i j : Fin K, ∀ y ∈ Metric.closedBall (0 : Fin K → ℝ) 3,
        |coordPartial j (coordPartial i g) y| ≤ M₂ := by
  have : Nonempty (Fin K) := ⟨wfLastIdx K⟩
  obtain ⟨M₂, hM₂, hbd⟩ := wf_continuous_bound_ball3
    (fun p : Fin K × Fin K ↦ coordPartial p.2 (coordPartial p.1 g))
    fun p ↦ (contDiff_coordPartial_fin (m := 0) (contDiff_coordPartial_fin (m := 1) hg p.1)
      p.2).continuous
  exact ⟨M₂, hM₂, fun i j y hy ↦ hbd (i, j) y hy⟩

private def moranStepTaylorErr {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ) (n : MultiIndex K)
    (i j : Fin K) : ℝ :=
  let N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun k ↦ (n k : ℝ) / N
  let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
  let g : (Fin K → ℝ) → ℝ := fun z ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm z)
  f (rescaledMoranPoint n - EuclideanSpace.single i (1 / N) + EuclideanSpace.single j (1 / N)) -
    (f (rescaledMoranPoint n) + (∑ p : Fin K, v p * coordPartial p g y) +
      (1 / 2 : ℝ) * ∑ p : Fin K, ∑ r : Fin K, v p * v r * coordPartial r (coordPartial p g) y)

private lemma moranStep_ball3 {K : ℕ} {n : MultiIndex K} (hn : 1 ≤ multiIndexTotal n)
    (i j : Fin K) {s : ℝ} (hs : s ∈ uIoo (0 : ℝ) 1) :
    let N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun k ↦ (n k : ℝ) / N
    let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
    y + s • v ∈ Metric.closedBall (0 : Fin K → ℝ) 3 := by
  dsimp only; set N : ℝ := (multiIndexTotal n : ℝ)
  have hN1 : (1 : ℝ) ≤ (multiIndexTotal n : ℝ) := by exact_mod_cast hn
  let y : Fin K → ℝ := fun k ↦ (n k : ℝ) / N
  let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
  have hy_norm : ‖y‖ ≤ 1 := by
    have hy_eq : EuclideanSpace.equiv (Fin K) ℝ (rescaledMoranPoint n) = y := by
      ext k; rw [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, rescaledMoranPoint_apply]
    rw [← hy_eq]; exact simplex_pi_norm_le_one (rescaledMoranPoint_mem_wfSimplex hn)
  have hv_norm : ‖v‖ ≤ 2 / N := moran_step_pi_norm_le_two hN1 i j
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le zero_le_one] using uIoo_subset_uIcc_self hs
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs01.1], hs01.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y + s • v‖ ≤ ‖y‖ + |s| * ‖v‖ :=
        (norm_add_le y (s • v)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ 1 + 1 * (2 / N) := by gcongr
    _ ≤ 1 + 1 * 2 := by gcongr; exact div_le_self zero_le_two hN1
    _ = 3 := by norm_num

private lemma moranStep_eval_bridge {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ) (n : MultiIndex K)
    (i j : Fin K) :
    let N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun k ↦ (n k : ℝ) / N
    let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
    let g : (Fin K → ℝ) → ℝ := fun z ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm z)
    g (y + v) = f (rescaledMoranPoint n - EuclideanSpace.single i (1 / N) +
        EuclideanSpace.single j (1 / N)) ∧ g y = f (rescaledMoranPoint n) := by
  dsimp only; refine ⟨congrArg f ?_, congrArg f ?_⟩ <;> ext k <;>
    rw [EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply]
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, rescaledMoranPoint_apply,
      Pi.add_apply, Pi.div_apply, Pi.sub_apply, Pi.single_apply]; split_ifs <;> ring
  · rw [rescaledMoranPoint_apply]

private lemma wf_sum_erase_abs_le {K : ℕ} {y : Fin K → ℝ} (hy_nn : ∀ i, 0 ≤ y i)
    (hy_sum : ∑ i, y i = 1) (a b : Fin K → Fin K → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, (∑ j ∈ Finset.univ.erase i, |a i j|) ≤ A)
    (hb : ∀ i, ∀ j ∈ Finset.univ.erase i, |b i j| ≤ B) :
    |∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * a i j * b i j| ≤ A * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin K, |∑ j ∈ Finset.univ.erase i, y i * a i j * b i j|
      ≤ ∑ i : Fin K, y i * (A * B) := Finset.sum_le_sum fun i _ ↦ by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.univ.erase i, |y i * a i j * b i j|
              ≤ ∑ j ∈ Finset.univ.erase i, y i * (|a i j| * B) := Finset.sum_le_sum fun j hj ↦ by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hy_nn i), mul_assoc]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hb i j hj) (abs_nonneg _)) (hy_nn i)
            _ = y i * ((∑ j ∈ Finset.univ.erase i, |a i j|) * B) := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ ≤ y i * (A * B) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (ha i) hB) (hy_nn i)
    _ = A * B := by rw [← Finset.sum_mul, hy_sum, one_mul]

private lemma rescaledMoran_taylor_master_bound {K : ℕ} (α : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ContDiff ℝ 2 (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)))
    {n : MultiIndex K} (hn : 1 ≤ multiIndexTotal n) {M₂ E₁ : ℝ} (hM₂ : 0 ≤ M₂) (hE₁ : 0 ≤ E₁)
    (hbd2 : ∀ i j : Fin K, ∀ y ∈ Metric.closedBall (0 : Fin K → ℝ) 3,
      |coordPartial j (coordPartial i
        (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))) y| ≤ M₂)
    (hrem_pair : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
      |moranStepTaylorErr f n i j| ≤ E₁ / (multiIndexTotal n : ℝ) ^ 2) :
    |(1 / 2 : ℝ) * (multiIndexTotal n : ℝ) ^ 2 *
        rescaledMoranGenerator α n f (rescaledMoranPoint n) -
      wfGenerator α f (rescaledMoranPoint n)| ≤ (1 / 2 : ℝ) * ((1 + ∑ j, |α j|) * E₁ +
        2 * (∑ j, |α j|) * M₂ / (multiIndexTotal n : ℝ)) := by
  let g : (Fin K → ℝ) → ℝ := fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)
  set N : ℝ := (multiIndexTotal n : ℝ); set y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
  have hN1 : (1 : ℝ) ≤ (multiIndexTotal n : ℝ) := by exact_mod_cast hn
  have hN_pos : 0 < N := by linarith
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hy_eq : EuclideanSpace.equiv (Fin K) ℝ (rescaledMoranPoint n) = y := by
    ext i; rw [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, rescaledMoranPoint_apply]
  have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hy_sum : ∑ i, y i = 1 := by
    simp only [y, ← Finset.sum_div, ← Nat.cast_sum, ← multiIndexTotal_apply]; exact div_self hN_ne
  have hy_in_B : y ∈ Metric.closedBall (0 : Fin K → ℝ) 3 := by
    rw [Metric.mem_closedBall, dist_zero_right, ← hy_eq]
    exact (simplex_pi_norm_le_one (rescaledMoranPoint_mem_wfSimplex hn)).trans (by norm_num)
  rw [rescaledMoranGenerator_apply, wfGenerator_apply, hy_eq,
    multivariateDiffusionGenerator_apply]; dsimp only
  let rem1 := (1 / 2 : ℝ) * N ^ 2 * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
    y i * ((α j + n j) / N) * moranStepTaylorErr f n i j
  let rem2 := (1 / 4 : ℝ) * (1 / N) * ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * α j *
    (coordPartial i (coordPartial i g) y + coordPartial j (coordPartial j g) y -
      2 * coordPartial i (coordPartial j g) y)
  have hsplit : (1 / 2 : ℝ) * N ^ 2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        ((n i : ℝ) / N) * ((α j + n j) / N) * (f (rescaledMoranPoint n -
          EuclideanSpace.single i (1 / N) + EuclideanSpace.single j (1 / N)) -
          f (rescaledMoranPoint n))) -
      (∑ i : Fin K, wfDrift α y i * coordPartial i g y +
        (1 / 2 : ℝ) * ∑ i : Fin K, ∑ j : Fin K, wfCovMatrix y i j *
          coordPartial i (coordPartial j g) y) = rem1 + rem2 := by
    have hmain : (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, ((n i : ℝ) / N) * ((α j + n j) / N) *
          (f (rescaledMoranPoint n - EuclideanSpace.single i (1 / N) +
            EuclideanSpace.single j (1 / N)) - f (rescaledMoranPoint n))) =
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
          y i * ((α j + n j) / N) * moranStepTaylorErr f n i j) +
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * ((α j + n j) / N) *
          (∑ p : Fin K, (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
            coordPartial p g y)) +
        (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, y i * ((α j + n j) / N) * ((1 / 2 : ℝ) *
          ∑ p : Fin K, ∑ r : Fin K,
            (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) p) / N) *
            (((Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) r) / N) *
            coordPartial r (coordPartial p g) y)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp [moranStepTaylorErr, g, y]; ring
    have h1 := rescaledMoran_firstOrder_sum α n (g := g) hn
    have h2 := rescaledMoran_secondOrder_diff α n (g := g) hf hn
    dsimp only at h1 h2; rw [hmain, mul_add, mul_add]; change (rem1 + _) + _ - _ = rem1 + rem2
    dsimp only [rem2, y, N] at h1 h2 ⊢; rw [h1]; linarith [h2]
  let A_α : ℝ := ∑ j : Fin K, |α j|
  have hrate : ∀ i : Fin K,
      ∑ j ∈ Finset.univ.erase i, |(α j + (n j : ℝ)) / N| ≤ 1 + A_α := fun i ↦ by
    have h1 : ∀ j : Fin K, |(α j + (n j : ℝ)) / N| ≤ |α j| + y j := fun j ↦ by
      rw [abs_div, abs_of_pos hN_pos]
      have hnj : |(n j : ℝ)| = (n j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      calc |α j + (n j : ℝ)| / N ≤ (|α j| + (n j : ℝ)) / N := by
            gcongr; simpa only [hnj] using abs_add_le (α j) (n j)
        _ = |α j| / N + y j := by dsimp [y]; ring
        _ ≤ |α j| + y j := by gcongr; exact div_le_self (abs_nonneg _) hN1
    calc ∑ j ∈ Finset.univ.erase i, |(α j + (n j : ℝ)) / N|
        ≤ ∑ j ∈ Finset.univ.erase i, (|α j| + y j) := Finset.sum_le_sum fun j _ ↦ h1 j
      _ ≤ ∑ j : Fin K, (|α j| + y j) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset _ _) fun j _ _ ↦ add_nonneg (abs_nonneg _) (hy_nn j)
      _ = 1 + A_α := by rw [Finset.sum_add_distrib, hy_sum]; dsimp [A_α]; ring
  have hrem1 : |rem1| ≤ (1 / 2 : ℝ) * ((1 + A_α) * E₁) := by
    have hs := wf_sum_erase_abs_le hy_nn hy_sum (fun _ j ↦ (α j + n j) / N)
      (moranStepTaylorErr f n) (by positivity) hrate hrem_pair
    dsimp [rem1]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * N ^ 2)]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hN_ne])
  have hrem2 : |rem2| ≤ (1 / 2 : ℝ) * (2 * A_α * M₂ / N) := by
    let D2 := fun i j : Fin K ↦ coordPartial i (coordPartial i g) y +
      coordPartial j (coordPartial j g) y - 2 * coordPartial i (coordPartial j g) y
    have hD2 : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i, |D2 i j| ≤ 4 * M₂ := fun i j _ ↦ by
      have hA := hbd2 i i y hy_in_B; have hB := hbd2 j j y hy_in_B; have hC := hbd2 j i y hy_in_B
      have ht1 := abs_sub (coordPartial i (coordPartial i g) y +
        coordPartial j (coordPartial j g) y) (2 * coordPartial i (coordPartial j g) y)
      have ht2 := abs_add_le (coordPartial i (coordPartial i g) y)
        (coordPartial j (coordPartial j g) y)
      have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg zero_le_two
      rw [abs_mul, h2] at ht1; dsimp [D2]; linarith
    have hs := wf_sum_erase_abs_le hy_nn hy_sum (fun _ j ↦ α j) D2 (by positivity)
      (fun i ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ ↦ abs_nonneg _) hD2
    dsimp only [rem2]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * (1 / N))]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  rw [show (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)) = g from rfl, hsplit]
  exact (abs_add_le rem1 rem2).trans ((add_le_add hrem1 hrem2).trans_eq (by ring))

/-- Quantitative $O(|\mathbf{n}|^{-1})$ Taylor approximation of `wfGenerator` by
`rescaledMoranGenerator` for $C^3$ observables. -/
theorem exists_rescaledMoranGenerator_taylor_bound {K : ℕ} [NeZero K] (α : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ContDiff ℝ 3 (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : MultiIndex K, 1 ≤ multiIndexTotal n →
      |(1 / 2 : ℝ) * (multiIndexTotal n : ℝ) ^ 2 *
          rescaledMoranGenerator α n f (rescaledMoranPoint n) -
        wfGenerator α f (rescaledMoranPoint n)| ≤ C / (multiIndexTotal n : ℝ) := by
  let g : (Fin K → ℝ) → ℝ := fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)
  obtain ⟨M₂, hM₂, hbd2⟩ := wf_second_partials_bounded (hf.of_le (by norm_num))
  have : Nonempty (Fin K) := ⟨wfLastIdx K⟩
  obtain ⟨M₃, hM₃, hbd3⟩ := wf_continuous_bound_ball3
    (fun p : Fin K × Fin K × Fin K ↦
      coordPartial p.2.2 (coordPartial p.2.1 (coordPartial p.1 g)))
    (fun p ↦ (contDiff_coordPartial_fin (m := 0) (contDiff_coordPartial_fin (m := 1)
      (contDiff_coordPartial_fin (m := 2) hf p.1) p.2.1) p.2.2).continuous)
  let A_α : ℝ := ∑ j : Fin K, |α j|; let E_coeff : ℝ := 4 * (K : ℝ) ^ 3 * M₃ / 3
  refine ⟨(1 / 2 : ℝ) * ((1 + A_α) * E_coeff + 2 * A_α * M₂), by positivity, fun n hn ↦ ?_⟩
  set N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
  have hN1 : (1 : ℝ) ≤ (multiIndexTotal n : ℝ) := by exact_mod_cast hn
  have hrem_pair : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
      |moranStepTaylorErr f n i j| ≤ (E_coeff / N) / N ^ 2 := fun i j _ ↦ by
    let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
    have hv_coord : ∀ p : Fin K, |v p| ≤ 2 / N := fun p ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v p).trans (moran_step_pi_norm_le_two hN1 i j)
    have hbd3_line : ∀ s ∈ uIoo (0 : ℝ) 1,
        |iteratedDeriv 3 (fun t : ℝ ↦ g (y + t • v)) s| ≤ 8 * (K : ℝ) ^ 3 * M₃ / N ^ 3 :=
      fun s hs ↦ by
        rw [line_iteratedDeriv_three hf]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
            Finset.abs_sum_le_sum_abs _ _)).trans ((Finset.sum_le_sum (g := fun _ : Fin K ↦
            ∑ _ : Fin K, ∑ _ : Fin K, (2 / N) ^ 3 * M₃) fun p _ ↦
            Finset.sum_le_sum (g := fun _ : Fin K ↦ ∑ _ : Fin K, (2 / N) ^ 3 * M₃) fun r _ ↦
            Finset.sum_le_sum fun q _ ↦ ?_).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)))
        rw [abs_mul, abs_mul, abs_mul]
        have hpqr : |v p| * |v r| * |v q| ≤ (2 / N) ^ 3 := by
          simpa [pow_three, mul_assoc] using mul_le_mul (mul_le_mul (hv_coord p) (hv_coord r)
            (abs_nonneg _) (by positivity)) (hv_coord q) (abs_nonneg _) (by positivity)
        exact mul_le_mul hpqr (hbd3 (p, r, q) (y + s • v) (moranStep_ball3 hn i j hs))
          (abs_nonneg _) (by positivity)
    have hline3 : ContDiff ℝ 3 (fun t : ℝ ↦ g (y + t • v)) :=
      hf.comp (contDiff_const.add ((contDiff_id (𝕜 := ℝ)).smul contDiff_const))
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 2) (x₀ := 0) (x := 1)
      (fun t _ ↦ hline3.contDiffAt) hbd3_line
    have h2 := congrFun (line_iteratedDeriv_two (hf.of_le (by norm_num)) y v) 0
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    rw [TauCeti.taylorWithinEval_univ_two, zero_smul, add_zero, sub_zero, one_pow, mul_one,
      h2, line_deriv_eq (hf.differentiable (by norm_num))] at hrem
    simp only [zero_smul, add_zero, abs_one, one_pow, mul_one,
      show (2 + 1 : ℕ).factorial = 6 by decide, Nat.cast_ofNat] at hrem
    obtain ⟨hpt1, hpt0⟩ := moranStep_eval_bridge f n i j
    dsimp only at hpt1 hpt0
    dsimp only [g, y, v] at hrem
    rw [one_smul, hpt1, hpt0] at hrem
    dsimp only [moranStepTaylorErr]; exact hrem.trans_eq (by dsimp [E_coeff]; ring)
  exact (rescaledMoran_taylor_master_bound α (hf.of_le (by norm_num)) hn hM₂ (by positivity)
    hbd2 hrem_pair).trans_eq (by dsimp [A_α]; ring)

/-- $C^2$ convergence of the rescaled Moran generator to the Wright–Fisher diffusion generator:
$\frac{1}{2}|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) -
\mathcal{A} f(x_{\mathbf{n}}) \to 0$ as $|\mathbf{n}| \to \infty$. -/
theorem tendsto_rescaledMoranGenerator_sub_wfGenerator {K : ℕ} [NeZero K] (α : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ContDiff ℝ 2 (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))) :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : MultiIndex K, N₀ ≤ multiIndexTotal n →
      |(1 / 2 : ℝ) * (multiIndexTotal n : ℝ) ^ 2 *
          rescaledMoranGenerator α n f (rescaledMoranPoint n) -
        wfGenerator α f (rescaledMoranPoint n)| ≤ ε := by
  intro ε hε
  let g : (Fin K → ℝ) → ℝ := fun y ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y)
  let B : Set (Fin K → ℝ) := Metric.closedBall (0 : Fin K → ℝ) 3
  obtain ⟨M₂, hM₂, hbd2⟩ := wf_second_partials_bounded hf
  let A_α : ℝ := ∑ j : Fin K, |α j|; let M_rate : ℝ := 1 + A_α
  have hM_rate : 0 < M_rate := by positivity
  let η : ℝ := ε / (2 * (K : ℝ) ^ 2 * M_rate)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hη : 0 < η := by positivity
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ p r : Fin K, ∀ z₁ ∈ B, ∀ z₂ ∈ B, dist z₁ z₂ < δ →
      |coordPartial r (coordPartial p g) z₁ - coordPartial r (coordPartial p g) z₂| < η := by
    have hδ : ∀ p r : Fin K, ∃ δpr > 0, ∀ z₁ ∈ B, ∀ z₂ ∈ B, dist z₁ z₂ < δpr →
        |coordPartial r (coordPartial p g) z₁ - coordPartial r (coordPartial p g) z₂| < η :=
      fun p r ↦ Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : Fin K → ℝ) 3).uniformContinuousOn_of_continuous
          ((contDiff_coordPartial_fin (m := 0)
            (contDiff_coordPartial_fin (m := 1) hf p) r).continuous.continuousOn)) η hη
    choose δpr hδpos hδbd using hδ
    let δmin := Finset.univ.inf' ⟨(wfLastIdx K, wfLastIdx K), Finset.mem_univ _⟩
      fun p : Fin K × Fin K ↦ δpr p.1 p.2
    refine ⟨δmin, (Finset.lt_inf'_iff ⟨(wfLastIdx K, wfLastIdx K), Finset.mem_univ _⟩).mpr
      fun p _ ↦ hδpos p.1 p.2, fun p r z₁ hz₁ z₂ hz₂ hd ↦
      hδbd p r z₁ hz₁ z₂ hz₂ (lt_of_lt_of_le hd (Finset.inf'_le _ (Finset.mem_univ (p, r))))⟩
  obtain ⟨δ, hδ, hδ_bd⟩ := hex_δ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / δ); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * A_α * M₂ / ε)
  refine ⟨max 1 (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ multiIndexTotal n := le_trans (le_max_left _ _) hn
  set N : ℝ := (multiIndexTotal n : ℝ); let y : Fin K → ℝ := fun i ↦ (n i : ℝ) / N
  have hN1 : (1 : ℝ) ≤ (multiIndexTotal n : ℝ) := by exact_mod_cast hn1
  have hN_pos : 0 < N := by linarith
  have h2N_lt_δ : 2 / N < δ := by
    have h1 : 2 / δ < (multiIndexTotal n : ℝ) := lt_of_lt_of_le hN₁
      (by exact_mod_cast le_trans ((le_max_left N₁ N₂).trans (le_max_right 1 _)) hn)
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ).mp h1 |> fun h ↦ by linarith)
  have hy_in_B : y ∈ B := by
    have hy_eq : EuclideanSpace.equiv (Fin K) ℝ (rescaledMoranPoint n) = y := by
      ext i; rw [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, rescaledMoranPoint_apply]
    rw [Metric.mem_closedBall, dist_zero_right, ← hy_eq]
    exact (simplex_pi_norm_le_one (rescaledMoranPoint_mem_wfSimplex hn1)).trans (by norm_num)
  have hrem_pair : ∀ i : Fin K, ∀ j ∈ Finset.univ.erase i,
      |moranStepTaylorErr f n i j| ≤ (2 * (K : ℝ) ^ 2 * η) / N ^ 2 := fun i j _ ↦ by
    let v : Fin K → ℝ := (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ) : Fin K → ℝ) / fun _ ↦ N
    have hv_norm : ‖v‖ ≤ 2 / N := moran_step_pi_norm_le_two hN1 i j
    have hv_coord : ∀ p : Fin K, |v p| ≤ 2 / N := fun p ↦ by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm v p).trans hv_norm
    have hη_v : ∀ p r : Fin K, ∀ s ∈ uIoo (0 : ℝ) 1,
        |coordPartial r (coordPartial p g) (y + s • v) -
          coordPartial r (coordPartial p g) y| ≤ η := fun p r s hs ↦ by
      have hs01 : s ∈ Icc (0 : ℝ) 1 := by
        simpa [uIcc_of_le zero_le_one] using uIoo_subset_uIcc_self hs
      have hdist : dist (y + s • v) y < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |s| * ‖v‖ ≤ 1 * (2 / N) := by gcongr; exact abs_le.mpr ⟨by linarith [hs01.1], hs01.2⟩
          _ < δ := by linarith
      exact (hδ_bd p r (y + s • v) (moranStep_ball3 hn1 i j hs) y hy_in_B hdist).le
    have hbd_line := line_taylor2_diff_bound_of_C2 hf y v hη_v hv_coord
    obtain ⟨hpt1, hpt0⟩ := moranStep_eval_bridge f n i j
    dsimp only at hpt1 hpt0; rw [hpt1, hpt0] at hbd_line
    dsimp only [moranStepTaylorErr]; exact hbd_line.trans_eq (by ring)
  have hmaster := rescaledMoran_taylor_master_bound α hf hn1 hM₂ (by positivity) hbd2 hrem_pair
  have h1 : (1 / 2 : ℝ) * (M_rate * (2 * (K : ℝ) ^ 2 * η)) = ε / 2 := by
    dsimp [η, M_rate, A_α]; field_simp [hKpos.ne', hM_rate.ne']
  have h2 : (1 / 2 : ℝ) * (2 * A_α * M₂ / N) ≤ ε / 2 := by
    have h4 : 2 * A_α * M₂ / ε < (multiIndexTotal n : ℝ) := lt_of_lt_of_le hN₂
      (by exact_mod_cast le_trans ((le_max_right N₁ N₂).trans (le_max_right 1 _)) hn)
    have : 2 * A_α * M₂ / N ≤ ε := by rw [div_le_iff₀ hN_pos]; linarith [(div_lt_iff₀ hε).mp h4]
    linarith
  linarith [hmaster]

/-- Companion $1/2$-prefactor limit: $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}})
\to 2 \mathcal{A} f$ on $C^2(\mathbb{R}^K)$. -/
theorem rescaledMoranGenerator_unscaled_limit_gap {K : ℕ} [NeZero K] (α : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ContDiff ℝ 2 (fun y : Fin K → ℝ ↦ f ((EuclideanSpace.equiv (Fin K) ℝ).symm y))) :
    ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : MultiIndex K, N₀ ≤ multiIndexTotal n →
      |(multiIndexTotal n : ℝ) ^ 2 * rescaledMoranGenerator α n f (rescaledMoranPoint n) -
        2 * wfGenerator α f (rescaledMoranPoint n)| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀, hbd⟩ :=
    tendsto_rescaledMoranGenerator_sub_wfGenerator α hf (ε / 2) (half_pos hε)
  refine ⟨N₀, hN₀, fun n hn ↦ ?_⟩
  have h1 := hbd n hn
  have heq : (multiIndexTotal n : ℝ) ^ 2 * rescaledMoranGenerator α n f (rescaledMoranPoint n) -
      2 * wfGenerator α f (rescaledMoranPoint n) =
      2 * ((1 / 2 : ℝ) * (multiIndexTotal n : ℝ) ^ 2 *
        rescaledMoranGenerator α n f (rescaledMoranPoint n) -
        wfGenerator α f (rescaledMoranPoint n)) := by ring
  rw [heq, abs_mul, abs_of_nonneg zero_le_two]; linarith

end RescaledMoranAndTaylor

end Papers.arxiv_2310_00599

end
