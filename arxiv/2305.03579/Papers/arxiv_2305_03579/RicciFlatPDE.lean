module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radek Suchánek, Stanislav Hronek,
   "Pseudo-Riemannian and Hessian Geometry Related to Monge-Amp\`ere Structures",
   arXiv:2305.03579, https://arxiv.org/abs/2305.03579, DOI:
   https://doi.org/10.5817/AM2022-5-329. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2305_03579.PluckerCorrespondence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Classification of Ricci-Flat Lychagin–Rubtsov PDE Solutions on Open Connected Domains

Formalizes the pure PDE classification of the Ricci-flatness system $R_{ij} = 0$ for the
Lychagin–Rubtsov metric $g_\alpha$ with $A = B = C = 0$ on open connected domains
$U \subseteq \mathbb{R}^4$ (`arXiv:2305.03579`, Section 2.1, Proposition 2.3, equations
`(181)`–`(197)` and `(170)`–`(174)`), avoiding division by $D_x$ and taking logarithms via the
reciprocal square-root substitution $L = (\varepsilon D)^{-1/2}$.

## Main declarations

- `Papers.arxiv_2305_03579.RicciFlatPDESystem`,
  `Papers.arxiv_2305_03579.ricciFlatPDESystem_def`,
  `Papers.arxiv_2305_03579.ricciFlatPDESystem_iff`: the seven-equation second-order PDE
  system on $D : \mathbb{R}^4 \to \mathbb{R}$ over a domain $U \subseteq \mathbb{R}^4$ with
  coordinate indices `0 ↦ x`, `1 ↦ y`, `2 ↦ p`, `3 ↦ q`.
- `Papers.arxiv_2305_03579.ricciFlatPDESystem_eps_ricciFlatD`,
  `Papers.arxiv_2305_03579.ricciFlatPDESystem_ricciFlatD`: converse verification that
  $z \mapsto \varepsilon \cdot \mathrm{ricciFlatD}\, c\, z$ solves `RicciFlatPDESystem` on any
  open set where `ricciFlatDenom c z ≠ 0` whenever `ricciFlatParamCond c` holds.
- `Papers.arxiv_2305_03579.ricciFlatPDESystem_iff_eps_ricciFlatD`: complete classification of
  nonzero $C^3$ solutions of `RicciFlatPDESystem` on nonempty open connected domains
  $U \subseteq \mathbb{R}^4$ as $D(z) = \varepsilon \cdot \mathrm{ricciFlatD}\, c\, z$ with
  $\varepsilon \in \{1, -1\}$ and `ricciFlatParamCond c`.
- `Papers.arxiv_2305_03579.ricciFlatPDESystem_neg_one`,
  `Papers.arxiv_2305_03579.exists_nonconst_ricciFlatPDESystem`: separation and non-vacuity
  witnesses showing that `D = -1` solves the PDE system without having the positive form
  `ricciFlatD c`, and constructing a non-constant solution on the positive orthant.

## Source correspondence

- `main.tex` (`arXiv:2305.03579`):
  - `\label{intermediate step 2}`, `\label{intermediate step 4}`
    (eqs. `(181)`–`(197)`): `RicciFlatPDESystem`.
  - `\label{proposition 1}`, `\label{cond}` (eqs. `(170)`–`(174)`):
    `ricciFlatPDESystem_eps_ricciFlatD`, `ricciFlatPDESystem_ricciFlatD`,
    `ricciFlatPDESystem_iff_eps_ricciFlatD`.

## Formalization Notes

In Section 2.1, Proposition 2.3 states that the Ricci-flat solutions are
$D(x, y, p, q) = (c_1 + c_2 x + c_3 y + c_4 p + c_5 q + c_6(xp + yq))^{-2}$ with
$c_2 c_4 + c_3 c_5 - c_1 c_6 = 0$, omitting the negative branch $D < 0$: since every equation in
`(181)`–`(197)` is homogeneous of degree $2$ in $D$, negating any solution gives another solution
(`ricciFlatPDESystem_eps_ricciFlatD` with $\varepsilon = -1$, and concretely `D = -1` in
`ricciFlatPDESystem_neg_one`). The complete classification for nonzero $C^3$ solutions on a
nonempty open connected domain $U \subseteq \mathbb{R}^4$ is
$D = \varepsilon (c_1 + c_2 x + c_3 y + c_4 p + c_5 q + c_6(xp + yq))^{-2}$ with
$\varepsilon \in \{1, -1\}$ (`ricciFlatPDESystem_iff_eps_ricciFlatD`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2305_03579

/-! ### 1. The Ricci-Flat PDE System -/

section PDESystem

/-- **Ricci-flatness PDE system** for the metric coefficient `D : (Fin 4 → ℝ) → ℝ` on a domain
`U ⊆ Fin 4 → ℝ` under coordinate convention `0 ↦ x`, `1 ↦ y`, `2 ↦ p`, `3 ↦ q`. -/
def RicciFlatPDESystem (D : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ z ∈ U,
    (∀ i : Fin 4, 3 * (coordDeriv i D z) ^ 2 - 2 * D z * coordDeriv i (coordDeriv i D) z = 0) ∧
      3 * coordDeriv 0 D z * coordDeriv 1 D z - 2 * D z * coordDeriv 1 (coordDeriv 0 D) z = 0 ∧
      3 * coordDeriv 0 D z * coordDeriv 3 D z - 2 * D z * coordDeriv 3 (coordDeriv 0 D) z = 0 ∧
      3 * coordDeriv 2 D z * coordDeriv 1 D z - 2 * D z * coordDeriv 1 (coordDeriv 2 D) z = 0 ∧
      3 * coordDeriv 2 D z * coordDeriv 3 D z - 2 * D z * coordDeriv 3 (coordDeriv 2 D) z = 0 ∧
      -2 * D z * coordDeriv 3 (coordDeriv 1 D) z + 3 * coordDeriv 0 D z * coordDeriv 2 D z -
        4 * D z * coordDeriv 2 (coordDeriv 0 D) z = 0 ∧
      -2 * D z * coordDeriv 2 (coordDeriv 0 D) z + 3 * coordDeriv 1 D z * coordDeriv 3 D z -
        4 * D z * coordDeriv 3 (coordDeriv 1 D) z = 0

/-- Definitional unfolding of `RicciFlatPDESystem`. -/
theorem ricciFlatPDESystem_def (D : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    RicciFlatPDESystem D U =
      (∀ z ∈ U,
        (∀ i : Fin 4,
          3 * (coordDeriv i D z) ^ 2 - 2 * D z * coordDeriv i (coordDeriv i D) z = 0) ∧
          3 * coordDeriv 0 D z * coordDeriv 1 D z -
            2 * D z * coordDeriv 1 (coordDeriv 0 D) z = 0 ∧
          3 * coordDeriv 0 D z * coordDeriv 3 D z -
            2 * D z * coordDeriv 3 (coordDeriv 0 D) z = 0 ∧
          3 * coordDeriv 2 D z * coordDeriv 1 D z -
            2 * D z * coordDeriv 1 (coordDeriv 2 D) z = 0 ∧
          3 * coordDeriv 2 D z * coordDeriv 3 D z -
            2 * D z * coordDeriv 3 (coordDeriv 2 D) z = 0 ∧
          -2 * D z * coordDeriv 3 (coordDeriv 1 D) z + 3 * coordDeriv 0 D z * coordDeriv 2 D z -
            4 * D z * coordDeriv 2 (coordDeriv 0 D) z = 0 ∧
          -2 * D z * coordDeriv 2 (coordDeriv 0 D) z + 3 * coordDeriv 1 D z * coordDeriv 3 D z -
            4 * D z * coordDeriv 3 (coordDeriv 1 D) z = 0) := by
  rfl

/-- Pointwise coordinate characterization of `RicciFlatPDESystem`. -/
@[simp, grind =]
theorem ricciFlatPDESystem_iff (D : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    RicciFlatPDESystem D U ↔
      ∀ z ∈ U,
        (∀ i : Fin 4,
          3 * (coordDeriv i D z) ^ 2 - 2 * D z * coordDeriv i (coordDeriv i D) z = 0) ∧
          3 * coordDeriv 0 D z * coordDeriv 1 D z -
            2 * D z * coordDeriv 1 (coordDeriv 0 D) z = 0 ∧
          3 * coordDeriv 0 D z * coordDeriv 3 D z -
            2 * D z * coordDeriv 3 (coordDeriv 0 D) z = 0 ∧
          3 * coordDeriv 2 D z * coordDeriv 1 D z -
            2 * D z * coordDeriv 1 (coordDeriv 2 D) z = 0 ∧
          3 * coordDeriv 2 D z * coordDeriv 3 D z -
            2 * D z * coordDeriv 3 (coordDeriv 2 D) z = 0 ∧
          -2 * D z * coordDeriv 3 (coordDeriv 1 D) z + 3 * coordDeriv 0 D z * coordDeriv 2 D z -
            4 * D z * coordDeriv 2 (coordDeriv 0 D) z = 0 ∧
          -2 * D z * coordDeriv 2 (coordDeriv 0 D) z + 3 * coordDeriv 1 D z * coordDeriv 3 D z -
            4 * D z * coordDeriv 3 (coordDeriv 1 D) z = 0 := by
  rfl

end PDESystem

/-! ### 2. Coordinate Derivative Calculus and Reciprocal-Square Identity -/

section CoordinateCalculus

private def eVec (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

private theorem pi_eq_sum_single (v : Fin 4 → ℝ) :
    v = ∑ i : Fin 4, v i • eVec i := by
  ext k
  simp [eVec, Finset.sum_apply, Pi.single_apply]

private theorem hasDerivAt_update_self (z : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    HasDerivAt (Function.update z i) (eVec i) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [eVec] using (hasDerivAt_id' t : HasDerivAt (fun x : ℝ ↦ x) 1 t)
  · simpa [eVec, Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const t (z j)

private theorem coordDeriv_congr_of_isOpen {f g : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hfg : ∀ w ∈ U, f w = g w) (i : Fin 4) {z : Fin 4 → ℝ} (hz : z ∈ U) :
    coordDeriv i f z = coordDeriv i g z := by
  rw [coordDeriv_def, coordDeriv_def]
  have hcont : ContinuousAt (Function.update z i) (z i) :=
    (hasDerivAt_update_self z i (z i)).continuousAt
  have hmem : ∀ᶠ t in 𝓝 (z i), Function.update z i t ∈ U := by
    refine hcont.preimage_mem_nhds ?_
    simpa using hU.mem_nhds hz
  exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono hmem fun t ht ↦ hfg _ ht)

private theorem coordDeriv_eq_fderiv {f : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    coordDeriv i f z = fderiv ℝ f z (eVec i) := by
  rw [coordDeriv_def]
  have hcomp : HasDerivAt (f ∘ Function.update z i) (fderiv ℝ f z (eVec i)) (z i) :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (z i) (hasDerivAt_update_self z i (z i)) (by simp)
  exact hcomp.deriv

private theorem contDiffOn_coordDeriv_of_isOpen {m : ℕ} {f : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f U)
    (i : Fin 4) : ContDiffOn ℝ m (coordDeriv i f) U := by
  have hf' : ContDiffOn ℝ m (fderiv ℝ f) U := by
    refine hf.fderiv_of_isOpen hU ?_
    norm_cast
  have hclm : ContDiffOn ℝ m (fun w ↦ fderiv ℝ f w (eVec i)) U :=
    hf'.clm_apply contDiffOn_const
  refine hclm.congr fun w hw ↦ ?_
  have hdiff : DifferentiableAt ℝ f w :=
    ((hf w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  exact coordDeriv_eq_fderiv hdiff i

private theorem coordDeriv_coordDeriv_eq_sndFDeriv {f : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : Fin 4 → ℝ} (hz : z ∈ U) (i j : Fin 4) :
    coordDeriv j (coordDeriv i f) z = fderiv ℝ (fderiv ℝ f) z (eVec j) (eVec i) := by
  have hcongr : ∀ w ∈ U, coordDeriv i f w = fderiv ℝ f w (eVec i) := fun w hw ↦
    coordDeriv_eq_fderiv (((hf w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt two_ne_zero) i
  rw [coordDeriv_congr_of_isOpen hU hcongr j hz]
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf' z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hhas : HasFDerivAt (fun w ↦ fderiv ℝ f w (eVec i))
      ((ContinuousLinearMap.apply ℝ ℝ (eVec i)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (eVec i)).hasFDerivAt.comp z hd.hasFDerivAt
  rw [coordDeriv_eq_fderiv hhas.differentiableAt j, hhas.fderiv]
  rfl

private theorem coordDeriv_coordDeriv_comm {f : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {z : Fin 4 → ℝ} (hz : z ∈ U) (i j : Fin 4) :
    coordDeriv j (coordDeriv i f) z = coordDeriv i (coordDeriv j f) z := by
  rw [coordDeriv_coordDeriv_eq_sndFDeriv hU hf hz i j,
    coordDeriv_coordDeriv_eq_sndFDeriv hU hf hz j i]
  have hsymm : IsSymmSndFDerivAt ℝ f z :=
    ((hf z hz).contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  exact hsymm (eVec j) (eVec i)

private theorem hasDerivAt_coord_slice {f : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f z) (i : Fin 4) :
    HasDerivAt (fun t ↦ f (Function.update z i t)) (coordDeriv i f z) (z i) := by
  rw [coordDeriv_def]
  have hdiff : DifferentiableAt ℝ (fun t ↦ f (Function.update z i t)) (z i) :=
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (z i) (hasDerivAt_update_self z i (z i))
      (by simp)).differentiableAt
  exact hdiff.hasDerivAt

private theorem coordDeriv_sub_of_differentiableAt {f g : (Fin 4 → ℝ) → ℝ} {z : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin 4) :
    coordDeriv i (fun w ↦ f w - g w) z = coordDeriv i f z - coordDeriv i g z := by
  rw [coordDeriv_def]
  exact ((hasDerivAt_coord_slice hf i).fun_sub (hasDerivAt_coord_slice hg i)).deriv

private theorem ricciFlatPDESystem_congr_of_isOpen {D₁ D₂ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (h : ∀ w ∈ U, D₁ w = D₂ w) (hPDE : RicciFlatPDESystem D₁ U) :
    RicciFlatPDESystem D₂ U := by
  rw [ricciFlatPDESystem_iff] at hPDE ⊢
  intro z hz
  have h1 : ∀ i, coordDeriv i D₂ z = coordDeriv i D₁ z := fun i ↦
    coordDeriv_congr_of_isOpen hU (fun w hw ↦ (h w hw).symm) i hz
  have h2 : ∀ i j, coordDeriv j (coordDeriv i D₂) z = coordDeriv j (coordDeriv i D₁) z :=
    fun i j ↦ coordDeriv_congr_of_isOpen hU
      (fun w hw ↦ coordDeriv_congr_of_isOpen hU (fun u hu ↦ (h u hu).symm) i hw) j hz
  rcases hPDE z hz with ⟨hdiag, h01, h03, h21, h23, h195, h196⟩
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [← h z hz, h1, h2] using hdiag i
  · simpa [← h z hz, h1, h2] using h01
  · simpa [← h z hz, h1, h2] using h03
  · simpa [← h z hz, h1, h2] using h21
  · simpa [← h z hz, h1, h2] using h23
  · simpa [← h z hz, h1, h2] using h195
  · simpa [← h z hz, h1, h2] using h196

private theorem coordDeriv_eps_inv_sq {L D : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hL_diff : ∀ w ∈ U, DifferentiableAt ℝ L w) (hL_ne : ∀ w ∈ U, L w ≠ 0)
    (ε : ℝ) (hD_eq : ∀ w ∈ U, D w = ε * ((L w) ^ 2)⁻¹) {z : Fin 4 → ℝ} (hz : z ∈ U)
    (i : Fin 4) :
    coordDeriv i D z = -2 * ε * ((L z) ^ 3)⁻¹ * coordDeriv i L z := by
  rw [coordDeriv_congr_of_isOpen hU hD_eq i hz, coordDeriv_def]
  have hL : HasDerivAt (fun t ↦ L (Function.update z i t)) (coordDeriv i L z) (z i) := by
    simpa using hasDerivAt_coord_slice (hL_diff z hz) i
  have hsq : HasDerivAt (fun t ↦ (L (Function.update z i t)) ^ 2)
      (2 * L (Function.update z i (z i)) ^ 1 * coordDeriv i L z) (z i) :=
    hL.fun_pow 2
  have hinv := (hsq.fun_inv (pow_ne_zero 2 (by simpa using hL_ne z hz))).const_mul ε
  rw [hinv.deriv]
  simp only [Function.update_eq_self]
  field_simp [hL_ne z hz]

private theorem coordDeriv_coordDeriv_eps_inv_sq {L D : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hL_cd : ContDiffOn ℝ 2 L U) (hL_ne : ∀ w ∈ U, L w ≠ 0)
    (ε : ℝ) (hD_eq : ∀ w ∈ U, D w = ε * ((L w) ^ 2)⁻¹) {z : Fin 4 → ℝ} (hz : z ∈ U)
    (i j : Fin 4) :
    coordDeriv j (coordDeriv i D) z =
      6 * ε * ((L z) ^ 4)⁻¹ * coordDeriv i L z * coordDeriv j L z -
        2 * ε * ((L z) ^ 3)⁻¹ * coordDeriv j (coordDeriv i L) z := by
  have hL_diff : ∀ w ∈ U, DifferentiableAt ℝ L w := fun w hw ↦
    ((hL_cd w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt two_ne_zero
  have hcongr : ∀ w ∈ U, coordDeriv i D w = -2 * ε * ((L w) ^ 3)⁻¹ * coordDeriv i L w :=
    fun w hw ↦ coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hw i
  rw [coordDeriv_congr_of_isOpen hU hcongr j hz, coordDeriv_def]
  have hL : HasDerivAt (fun t ↦ L (Function.update z j t)) (coordDeriv j L z) (z j) := by
    simpa using hasDerivAt_coord_slice (hL_diff z hz) j
  have hcube : HasDerivAt (fun t ↦ (L (Function.update z j t)) ^ 3)
      (3 * L (Function.update z j (z j)) ^ 2 * coordDeriv j L z) (z j) :=
    hL.fun_pow 3
  have hfac : HasDerivAt (fun t ↦ -2 * ε * ((L (Function.update z j t)) ^ 3)⁻¹)
      (-2 * ε * (-(3 * L (Function.update z j (z j)) ^ 2 * coordDeriv j L z) /
        ((L (Function.update z j (z j))) ^ 3) ^ 2)) (z j) :=
    (hcube.fun_inv (pow_ne_zero 3 (by simpa using hL_ne z hz))).const_mul (-2 * ε)
  have hLi_cd : ContDiffOn ℝ 1 (coordDeriv i L) U :=
    contDiffOn_coordDeriv_of_isOpen (m := 1) hU hL_cd i
  have hLi_diff : DifferentiableAt ℝ (coordDeriv i L) z :=
    ((hLi_cd z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hLi : HasDerivAt (fun t ↦ coordDeriv i L (Function.update z j t))
      (coordDeriv j (coordDeriv i L) z) (z j) := by
    simpa using hasDerivAt_coord_slice hLi_diff j
  rw [(hfac.fun_mul hLi).deriv]
  simp only [Function.update_eq_self]
  field_simp [hL_ne z hz]
  ring

private theorem ricciPDE_term_eps_inv_sq {L D : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hL_cd : ContDiffOn ℝ 2 L U) (hL_ne : ∀ w ∈ U, L w ≠ 0)
    (ε : ℝ) (hD_eq : ∀ w ∈ U, D w = ε * ((L w) ^ 2)⁻¹) {z : Fin 4 → ℝ} (hz : z ∈ U)
    (i j : Fin 4) :
    3 * coordDeriv i D z * coordDeriv j D z - 2 * D z * coordDeriv j (coordDeriv i D) z =
      4 * ε ^ 2 * ((L z) ^ 5)⁻¹ * coordDeriv j (coordDeriv i L) z := by
  have hL_diff : ∀ w ∈ U, DifferentiableAt ℝ L w := fun w hw ↦
    ((hL_cd w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt two_ne_zero
  rw [hD_eq z hz, coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz i,
    coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz j,
    coordDeriv_coordDeriv_eps_inv_sq hU hL_cd hL_ne ε hD_eq hz i j]
  field_simp [hL_ne z hz]
  ring

private theorem ricciPDE_mixed_one_eps_inv_sq {L D : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hL_cd : ContDiffOn ℝ 2 L U) (hL_ne : ∀ w ∈ U, L w ≠ 0)
    (ε : ℝ) (hD_eq : ∀ w ∈ U, D w = ε * ((L w) ^ 2)⁻¹) {z : Fin 4 → ℝ} (hz : z ∈ U) :
    -2 * D z * coordDeriv 3 (coordDeriv 1 D) z + 3 * coordDeriv 0 D z * coordDeriv 2 D z -
        4 * D z * coordDeriv 2 (coordDeriv 0 D) z =
      4 * ε ^ 2 * ((L z) ^ 6)⁻¹ *
        (L z * (coordDeriv 3 (coordDeriv 1 L) z + 2 * coordDeriv 2 (coordDeriv 0 L) z) -
          3 * (coordDeriv 0 L z * coordDeriv 2 L z + coordDeriv 1 L z * coordDeriv 3 L z)) := by
  have hL_diff : ∀ w ∈ U, DifferentiableAt ℝ L w := fun w hw ↦
    ((hL_cd w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt two_ne_zero
  rw [hD_eq z hz,
    coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz 0,
    coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz 2,
    coordDeriv_coordDeriv_eps_inv_sq hU hL_cd hL_ne ε hD_eq hz 1 3,
    coordDeriv_coordDeriv_eps_inv_sq hU hL_cd hL_ne ε hD_eq hz 0 2]
  field_simp [hL_ne z hz]
  ring

private theorem ricciPDE_mixed_two_eps_inv_sq {L D : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hL_cd : ContDiffOn ℝ 2 L U) (hL_ne : ∀ w ∈ U, L w ≠ 0)
    (ε : ℝ) (hD_eq : ∀ w ∈ U, D w = ε * ((L w) ^ 2)⁻¹) {z : Fin 4 → ℝ} (hz : z ∈ U) :
    -2 * D z * coordDeriv 2 (coordDeriv 0 D) z + 3 * coordDeriv 1 D z * coordDeriv 3 D z -
        4 * D z * coordDeriv 3 (coordDeriv 1 D) z =
      4 * ε ^ 2 * ((L z) ^ 6)⁻¹ *
        (L z * (coordDeriv 2 (coordDeriv 0 L) z + 2 * coordDeriv 3 (coordDeriv 1 L) z) -
          3 * (coordDeriv 0 L z * coordDeriv 2 L z + coordDeriv 1 L z * coordDeriv 3 L z)) := by
  have hL_diff : ∀ w ∈ U, DifferentiableAt ℝ L w := fun w hw ↦
    ((hL_cd w hw).contDiffAt (hU.mem_nhds hw)).differentiableAt two_ne_zero
  rw [hD_eq z hz,
    coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz 1,
    coordDeriv_eps_inv_sq hU hL_diff hL_ne ε hD_eq hz 3,
    coordDeriv_coordDeriv_eps_inv_sq hU hL_cd hL_ne ε hD_eq hz 0 2,
    coordDeriv_coordDeriv_eps_inv_sq hU hL_cd hL_ne ε hD_eq hz 1 3]
  field_simp [hL_ne z hz]
  ring

end CoordinateCalculus

/-! ### 3. Derivatives of `ricciFlatDenom` and Converse Verification -/

section Converse

private theorem contDiff_ricciFlatDenom (c : Fin 6 → ℝ) :
    ContDiff ℝ 2 (ricciFlatDenom c) := by
  have hfun : ricciFlatDenom c = fun z : Fin 4 → ℝ ↦
      c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2 + z 1 * z 3) :=
    funext fun z ↦ ricciFlatDenom_def c z
  rw [hfun]
  have hp : ∀ i : Fin 4, ContDiff ℝ 2 (fun z : Fin 4 → ℝ ↦ z i) :=
    fun i ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i
  exact (((((contDiff_const.add (contDiff_const.mul (hp 0))).add
    (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2))).add
      (contDiff_const.mul (hp 3))).add
        (contDiff_const.mul (((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3)))))

private theorem deriv_const_add_mul (A B t : ℝ) :
    deriv (fun s ↦ A + B * s) t = B := by
  simp

private theorem coordDeriv_ricciFlatDenom (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) :
    coordDeriv 0 (ricciFlatDenom c) z = c 1 + c 5 * z 2 ∧
      coordDeriv 1 (ricciFlatDenom c) z = c 2 + c 5 * z 3 ∧
      coordDeriv 2 (ricciFlatDenom c) z = c 3 + c 5 * z 0 ∧
      coordDeriv 3 (ricciFlatDenom c) z = c 4 + c 5 * z 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coordDeriv_def]
    convert deriv_const_add_mul
      (c 0 + c 2 * z 1 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 1 * z 3)) (c 1 + c 5 * z 2) (z 0)
      using 2
    ext t
    rw [ricciFlatDenom_def]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    ring
  · rw [coordDeriv_def]
    convert deriv_const_add_mul
      (c 0 + c 1 * z 0 + c 3 * z 2 + c 4 * z 3 + c 5 * (z 0 * z 2)) (c 2 + c 5 * z 3) (z 1)
      using 2
    ext t
    rw [ricciFlatDenom_def]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    ring
  · rw [coordDeriv_def]
    convert deriv_const_add_mul
      (c 0 + c 1 * z 0 + c 2 * z 1 + c 4 * z 3 + c 5 * (z 1 * z 3)) (c 3 + c 5 * z 0) (z 2)
      using 2
    ext t
    rw [ricciFlatDenom_def]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    ring
  · rw [coordDeriv_def]
    convert deriv_const_add_mul
      (c 0 + c 1 * z 0 + c 2 * z 1 + c 3 * z 2 + c 5 * (z 0 * z 2)) (c 4 + c 5 * z 1) (z 3)
      using 2
    ext t
    rw [ricciFlatDenom_def]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    ring

private theorem coordDeriv_affine_coord (a b : ℝ) (k j : Fin 4) (z : Fin 4 → ℝ) :
    coordDeriv j (fun w : Fin 4 → ℝ ↦ a + b * w k) z = if j = k then b else 0 := by
  rw [coordDeriv_def]
  by_cases h : j = k
  · subst h
    simp [Function.update_self]
  · simp [Function.update_of_ne (Ne.symm h), h]

private theorem coordDeriv_coordDeriv_ricciFlatDenom (c : Fin 6 → ℝ) (z : Fin 4 → ℝ)
    (i j : Fin 4) :
    coordDeriv j (coordDeriv i (ricciFlatDenom c)) z =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
        c 5
      else
        0 := by
  fin_cases i
  · change coordDeriv j (coordDeriv 0 (ricciFlatDenom c)) z = _
    have hfn : coordDeriv 0 (ricciFlatDenom c) = fun w ↦ c 1 + c 5 * w 2 :=
      funext fun w ↦ (coordDeriv_ricciFlatDenom c w).1
    rw [hfn, coordDeriv_affine_coord]
    fin_cases j <;> simp
  · change coordDeriv j (coordDeriv 1 (ricciFlatDenom c)) z = _
    have hfn : coordDeriv 1 (ricciFlatDenom c) = fun w ↦ c 2 + c 5 * w 3 :=
      funext fun w ↦ (coordDeriv_ricciFlatDenom c w).2.1
    rw [hfn, coordDeriv_affine_coord]
    fin_cases j <;> simp
  · change coordDeriv j (coordDeriv 2 (ricciFlatDenom c)) z = _
    have hfn : coordDeriv 2 (ricciFlatDenom c) = fun w ↦ c 3 + c 5 * w 0 :=
      funext fun w ↦ (coordDeriv_ricciFlatDenom c w).2.2.1
    rw [hfn, coordDeriv_affine_coord]
    fin_cases j <;> simp
  · change coordDeriv j (coordDeriv 3 (ricciFlatDenom c)) z = _
    have hfn : coordDeriv 3 (ricciFlatDenom c) = fun w ↦ c 4 + c 5 * w 1 :=
      funext fun w ↦ (coordDeriv_ricciFlatDenom c w).2.2.2
    rw [hfn, coordDeriv_affine_coord]
    fin_cases j <;> simp

private theorem ricciFlatDenom_mixed_identity (c : Fin 6 → ℝ) (z : Fin 4 → ℝ) :
    ricciFlatDenom c z *
        (coordDeriv 3 (coordDeriv 1 (ricciFlatDenom c)) z +
          2 * coordDeriv 2 (coordDeriv 0 (ricciFlatDenom c)) z) -
      3 * (coordDeriv 0 (ricciFlatDenom c) z * coordDeriv 2 (ricciFlatDenom c) z +
        coordDeriv 1 (ricciFlatDenom c) z * coordDeriv 3 (ricciFlatDenom c) z) =
      -3 * (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) := by
  obtain ⟨h0, h1, h2, h3⟩ := coordDeriv_ricciFlatDenom c z
  have h02 : coordDeriv 2 (coordDeriv 0 (ricciFlatDenom c)) z = c 5 := by
    simp [coordDeriv_coordDeriv_ricciFlatDenom]
  have h13 : coordDeriv 3 (coordDeriv 1 (ricciFlatDenom c)) z = c 5 := by
    simp [coordDeriv_coordDeriv_ricciFlatDenom]
  rw [h0, h1, h2, h3, h02, h13, ricciFlatDenom_def]
  ring

/-- **Converse PDE verification with sign parameter**: for any `ε : ℝ` and `c : Fin 6 → ℝ`
satisfying `ricciFlatParamCond c`, the scaled metric coefficient `z ↦ ε * ricciFlatD c z`
satisfies `RicciFlatPDESystem` on every open domain `U` where `ricciFlatDenom c z ≠ 0`. -/
theorem ricciFlatPDESystem_eps_ricciFlatD (ε : ℝ) {c : Fin 6 → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hc : ricciFlatParamCond c) (hdenom : ∀ z ∈ U, ricciFlatDenom c z ≠ 0) :
    RicciFlatPDESystem (fun z ↦ ε * ricciFlatD c z) U := by
  rw [ricciFlatPDESystem_iff]
  have hL_cd : ContDiffOn ℝ 2 (ricciFlatDenom c) U := (contDiff_ricciFlatDenom c).contDiffOn
  have hD_eq : ∀ w ∈ U, (fun z ↦ ε * ricciFlatD c z) w = ε * ((ricciFlatDenom c w) ^ 2)⁻¹ :=
    fun w _ ↦ by simp [ricciFlatD_def]
  intro z hz
  have hterm : ∀ i j : Fin 4,
      3 * coordDeriv i (fun z ↦ ε * ricciFlatD c z) z *
          coordDeriv j (fun z ↦ ε * ricciFlatD c z) z -
        2 * (ε * ricciFlatD c z) *
          coordDeriv j (coordDeriv i (fun z ↦ ε * ricciFlatD c z)) z =
        4 * ε ^ 2 * ((ricciFlatDenom c z) ^ 5)⁻¹ *
          coordDeriv j (coordDeriv i (ricciFlatDenom c)) z := fun i j ↦
    ricciPDE_term_eps_inv_sq hU hL_cd hdenom ε hD_eq hz i j
  rw [ricciFlatParamCond_iff] at hc
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiag_L : coordDeriv i (coordDeriv i (ricciFlatDenom c)) z = 0 := by
      rw [coordDeriv_coordDeriv_ricciFlatDenom]
      fin_cases i <;> simp
    have ht := hterm i i
    rw [hdiag_L, mul_zero] at ht
    linarith [show (coordDeriv i (fun z ↦ ε * ricciFlatD c z) z) ^ 2 =
      coordDeriv i (fun z ↦ ε * ricciFlatD c z) z *
        coordDeriv i (fun z ↦ ε * ricciFlatD c z) z from sq _]
  · rw [hterm 0 1, coordDeriv_coordDeriv_ricciFlatDenom]
    simp
  · rw [hterm 0 3, coordDeriv_coordDeriv_ricciFlatDenom]
    simp
  · rw [hterm 2 1, coordDeriv_coordDeriv_ricciFlatDenom]
    simp
  · rw [hterm 2 3, coordDeriv_coordDeriv_ricciFlatDenom]
    simp
  · rw [ricciPDE_mixed_one_eps_inv_sq hU hL_cd hdenom ε hD_eq hz,
      ricciFlatDenom_mixed_identity, hc]
    ring
  · rw [ricciPDE_mixed_two_eps_inv_sq hU hL_cd hdenom ε hD_eq hz]
    have h02 : coordDeriv 2 (coordDeriv 0 (ricciFlatDenom c)) z = c 5 := by
      simp [coordDeriv_coordDeriv_ricciFlatDenom]
    have h13 : coordDeriv 3 (coordDeriv 1 (ricciFlatDenom c)) z = c 5 := by
      simp [coordDeriv_coordDeriv_ricciFlatDenom]
    have hid := ricciFlatDenom_mixed_identity c z
    rw [h02, h13] at hid ⊢
    rw [hc] at hid
    have hzero : ricciFlatDenom c z * (c 5 + 2 * c 5) -
        3 * (coordDeriv 0 (ricciFlatDenom c) z * coordDeriv 2 (ricciFlatDenom c) z +
          coordDeriv 1 (ricciFlatDenom c) z * coordDeriv 3 (ricciFlatDenom c) z) = 0 := by
      linarith
    rw [hzero, mul_zero]

/-- **Converse PDE verification**: for any `c : Fin 6 → ℝ` satisfying `ricciFlatParamCond c`,
`ricciFlatD c` satisfies `RicciFlatPDESystem` on every open domain `U` where
`ricciFlatDenom c z ≠ 0`. -/
theorem ricciFlatPDESystem_ricciFlatD {c : Fin 6 → ℝ} {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    (hc : ricciFlatParamCond c) (hdenom : ∀ z ∈ U, ricciFlatDenom c z ≠ 0) :
    RicciFlatPDESystem (ricciFlatD c) U := by
  have h := ricciFlatPDESystem_eps_ricciFlatD 1 hU hc hdenom
  simpa using h

end Converse

/-! ### 4. Complete Classification on Open Connected Domains -/

section Classification

/-- **Classification of Ricci-flat Lychagin–Rubtsov PDE solutions**: on a nonempty open connected
domain `U ⊆ Fin 4 → ℝ`, a nonzero `C^3` function `D` satisfies `RicciFlatPDESystem D U` if and
only if there exist `ε ∈ {1, -1}` and `c : Fin 6 → ℝ` with `ricciFlatParamCond c` such that
`ricciFlatDenom c z ≠ 0` and `D z = ε * ricciFlatD c z` for all `z ∈ U`. -/
theorem ricciFlatPDESystem_iff_eps_ricciFlatD {U : Set (Fin 4 → ℝ)} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty) {D : (Fin 4 → ℝ) → ℝ}
    (hD_cd : ContDiffOn ℝ 3 D U) (hD_ne : ∀ z ∈ U, D z ≠ 0) :
    RicciFlatPDESystem D U ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ c : Fin 6 → ℝ, ricciFlatParamCond c ∧
        ∀ z ∈ U, ricciFlatDenom c z ≠ 0 ∧ D z = ε * ricciFlatD c z := by
  refine ⟨fun hPDE ↦ ?_, ?_⟩
  · have hsign : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ U, 0 < ε * D z := by
      rcases hU_conn.mapsTo_Ioi_or_Iio hD_cd.continuousOn hD_ne with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun z hz ↦ by simpa using hpos hz⟩
      · exact ⟨-1, Or.inr rfl, fun z hz ↦ by
          have hz' : D z < 0 := hneg hz
          linarith⟩
    obtain ⟨ε, hε, hpos⟩ := hsign
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    let L : (Fin 4 → ℝ) → ℝ := fun z ↦ (Real.sqrt (ε * D z))⁻¹
    have hL_pos : ∀ z ∈ U, 0 < L z := fun z hz ↦
      inv_pos.mpr (Real.sqrt_pos.mpr (hpos z hz))
    have hL_ne : ∀ z ∈ U, L z ≠ 0 := fun z hz ↦ (hL_pos z hz).ne'
    have hD_eq : ∀ z ∈ U, D z = ε * ((L z) ^ 2)⁻¹ := fun z hz ↦ by
      have hsq : (L z) ^ 2 = (ε * D z)⁻¹ := by
        simp only [L, inv_pow, Real.sq_sqrt (hpos z hz).le]
      rw [hsq, inv_inv, ← mul_assoc, ← sq, hε2, one_mul]
    have hL_cd3 : ContDiffOn ℝ 3 L U := by
      have hsqrt : ContDiffOn ℝ 3 (fun z ↦ Real.sqrt (ε * D z)) U :=
        (contDiffOn_const.mul hD_cd).sqrt fun z hz ↦ (hpos z hz).ne'
      exact hsqrt.inv fun z hz ↦ (Real.sqrt_pos.mpr (hpos z hz)).ne'
    have hL_cd2 : ContDiffOn ℝ 2 L U := hL_cd3.of_le (by norm_num)
    have hL_sec : ∀ z ∈ U,
        (∀ i : Fin 4, coordDeriv i (coordDeriv i L) z = 0) ∧
          coordDeriv 1 (coordDeriv 0 L) z = 0 ∧
          coordDeriv 3 (coordDeriv 0 L) z = 0 ∧
          coordDeriv 1 (coordDeriv 2 L) z = 0 ∧
          coordDeriv 3 (coordDeriv 2 L) z = 0 ∧
          coordDeriv 2 (coordDeriv 0 L) z = coordDeriv 3 (coordDeriv 1 L) z := by
      intro z hz
      have hterm : ∀ i j : Fin 4,
          3 * coordDeriv i D z * coordDeriv j D z - 2 * D z * coordDeriv j (coordDeriv i D) z =
            4 * ((L z) ^ 5)⁻¹ * coordDeriv j (coordDeriv i L) z := fun i j ↦ by
        have ht := ricciPDE_term_eps_inv_sq hU_open hL_cd2 hL_ne ε hD_eq hz i j
        rwa [hε2, mul_one] at ht
      have hpref : 4 * ((L z) ^ 5)⁻¹ ≠ 0 :=
        mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 5 (hL_ne z hz)))
      rcases (ricciFlatPDESystem_iff D U).mp hPDE z hz with
        ⟨hdiag, h01, h03, h21, h23, h195, h196⟩
      refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h0 := hterm i i
        have hdiag_i : 3 * coordDeriv i D z * coordDeriv i D z -
            2 * D z * coordDeriv i (coordDeriv i D) z = 0 := by
          have hi := hdiag i
          linarith [show (coordDeriv i D z) ^ 2 = coordDeriv i D z * coordDeriv i D z from sq _]
        rw [hdiag_i, eq_comm, mul_eq_zero] at h0
        exact h0.resolve_left hpref
      · have h0 := hterm 0 1
        rw [h01, eq_comm, mul_eq_zero] at h0
        exact h0.resolve_left hpref
      · have h0 := hterm 0 3
        rw [h03, eq_comm, mul_eq_zero] at h0
        exact h0.resolve_left hpref
      · have h0 := hterm 2 1
        rw [h21, eq_comm, mul_eq_zero] at h0
        exact h0.resolve_left hpref
      · have h0 := hterm 2 3
        rw [h23, eq_comm, mul_eq_zero] at h0
        exact h0.resolve_left hpref
      · have hdiff : (3 * coordDeriv 0 D z * coordDeriv 2 D z -
            2 * D z * coordDeriv 2 (coordDeriv 0 D) z) -
            (3 * coordDeriv 1 D z * coordDeriv 3 D z -
              2 * D z * coordDeriv 3 (coordDeriv 1 D) z) = 0 := by
          linarith [h195, h196]
        rw [hterm 0 2, hterm 1 3, ← mul_sub, mul_eq_zero] at hdiff
        exact sub_eq_zero.mp (hdiff.resolve_left hpref)
    have hL0_cd2 : ContDiffOn ℝ 2 (coordDeriv 0 L) U :=
      contDiffOn_coordDeriv_of_isOpen (m := 2) hU_open hL_cd3 0
    have hL2_cd2 : ContDiffOn ℝ 2 (coordDeriv 2 L) U :=
      contDiffOn_coordDeriv_of_isOpen (m := 2) hU_open hL_cd3 2
    have hL02_cd1 : ContDiffOn ℝ 1 (coordDeriv 2 (coordDeriv 0 L)) U :=
      contDiffOn_coordDeriv_of_isOpen (m := 1) hU_open hL0_cd2 2
    have hL02_zero : ∀ z ∈ U, ∀ k : Fin 4, coordDeriv k (coordDeriv 2 (coordDeriv 0 L)) z = 0 := by
      intro z hz k
      fin_cases k
      · change coordDeriv 0 (coordDeriv 2 (coordDeriv 0 L)) z = 0
        rw [coordDeriv_coordDeriv_comm hU_open hL0_cd2 hz]
        rw [coordDeriv_congr_of_isOpen hU_open (fun w hw ↦ (hL_sec w hw).1 0) 2 hz]
        simp [coordDeriv_def]
      · change coordDeriv 1 (coordDeriv 2 (coordDeriv 0 L)) z = 0
        rw [coordDeriv_coordDeriv_comm hU_open hL0_cd2 hz]
        rw [coordDeriv_congr_of_isOpen hU_open (fun w hw ↦ (hL_sec w hw).2.1) 2 hz]
        simp [coordDeriv_def]
      · change coordDeriv 2 (coordDeriv 2 (coordDeriv 0 L)) z = 0
        have hcomm : ∀ w ∈ U, coordDeriv 2 (coordDeriv 0 L) w = coordDeriv 0 (coordDeriv 2 L) w :=
          fun w hw ↦ coordDeriv_coordDeriv_comm hU_open hL_cd2 hw 0 2
        rw [coordDeriv_congr_of_isOpen hU_open hcomm 2 hz,
          coordDeriv_coordDeriv_comm hU_open hL2_cd2 hz 0 2,
          coordDeriv_congr_of_isOpen hU_open (fun w hw ↦ (hL_sec w hw).1 2) 0 hz]
        simp [coordDeriv_def]
      · change coordDeriv 3 (coordDeriv 2 (coordDeriv 0 L)) z = 0
        have hcomm : ∀ w ∈ U, coordDeriv 2 (coordDeriv 0 L) w = coordDeriv 0 (coordDeriv 2 L) w :=
          fun w hw ↦ coordDeriv_coordDeriv_comm hU_open hL_cd2 hw 0 2
        rw [coordDeriv_congr_of_isOpen hU_open hcomm 3 hz,
          coordDeriv_coordDeriv_comm hU_open hL2_cd2 hz 0 3,
          coordDeriv_congr_of_isOpen hU_open (fun w hw ↦ (hL_sec w hw).2.2.2.2.1) 0 hz]
        simp [coordDeriv_def]
    have hL02_fderiv_zero : U.EqOn (fderiv ℝ (coordDeriv 2 (coordDeriv 0 L))) 0 := by
      intro z hz
      ext v
      have hdiff : DifferentiableAt ℝ (coordDeriv 2 (coordDeriv 0 L)) z :=
        ((hL02_cd1 z hz).contDiffAt (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
      rw [pi_eq_sum_single v, map_sum]
      simp only [map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← coordDeriv_eq_fderiv hdiff k, hL02_zero z hz k, mul_zero]
    obtain ⟨c5, hc5⟩ := hU_open.exists_is_const_of_fderiv_eq_zero hU_conn
      (hL02_cd1.differentiableOn one_ne_zero) hL02_fderiv_zero
    let Q : (Fin 4 → ℝ) → ℝ := ricciFlatDenom ![0, 0, 0, 0, 0, c5]
    let M : (Fin 4 → ℝ) → ℝ := fun z ↦ L z - Q z
    have hQ_cd : ContDiff ℝ 2 Q := contDiff_ricciFlatDenom _
    have hM_cd2 : ContDiffOn ℝ 2 M U := hL_cd2.sub hQ_cd.contDiffOn
    have hM_sec_zero : ∀ z ∈ U, ∀ i j : Fin 4, coordDeriv j (coordDeriv i M) z = 0 := by
      intro z hz i j
      have hsub : ∀ w ∈ U, coordDeriv i M w = coordDeriv i L w - coordDeriv i Q w := fun w hw ↦
        coordDeriv_sub_of_differentiableAt
          (((hL_cd2 w hw).contDiffAt (hU_open.mem_nhds hw)).differentiableAt two_ne_zero)
          (hQ_cd.contDiffAt.differentiableAt two_ne_zero) i
      rw [coordDeriv_congr_of_isOpen hU_open hsub j hz]
      have hLi_diff : DifferentiableAt ℝ (coordDeriv i L) z :=
        (((contDiffOn_coordDeriv_of_isOpen (m := 1) hU_open hL_cd2 i) z hz).contDiffAt
          (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
      have hQi_diff : DifferentiableAt ℝ (coordDeriv i Q) z := by
        have hQi_cd : ContDiffOn ℝ 1 (coordDeriv i Q) Set.univ :=
          contDiffOn_coordDeriv_of_isOpen (m := 1) isOpen_univ hQ_cd.contDiffOn i
        have hQi_at := (hQi_cd z (Set.mem_univ z)).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ z))
        exact hQi_at.differentiableAt one_ne_zero
      rw [coordDeriv_sub_of_differentiableAt hLi_diff hQi_diff j]
      have hQ_sec : coordDeriv j (coordDeriv i Q) z =
          if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
            c5
          else
            0 := by
        simpa [Q] using coordDeriv_coordDeriv_ricciFlatDenom ![0, 0, 0, 0, 0, c5] z i j
      have hL_ij : coordDeriv j (coordDeriv i L) z =
          if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
            c5
          else
            0 := by
        rcases hL_sec z hz with ⟨hdiag, h01, h03, h21, h23, h02_13⟩
        have h10 : coordDeriv 0 (coordDeriv 1 L) z = 0 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact h01
        have h30 : coordDeriv 0 (coordDeriv 3 L) z = 0 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact h03
        have h12 : coordDeriv 2 (coordDeriv 1 L) z = 0 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact h21
        have h32 : coordDeriv 2 (coordDeriv 3 L) z = 0 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact h23
        have h20 : coordDeriv 0 (coordDeriv 2 L) z = c5 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact hc5 z hz
        have h13 : coordDeriv 3 (coordDeriv 1 L) z = c5 := h02_13.symm.trans (hc5 z hz)
        have h31 : coordDeriv 1 (coordDeriv 3 L) z = c5 := by
          rw [coordDeriv_coordDeriv_comm hU_open hL_cd2 hz]; exact h13
        fin_cases i <;> fin_cases j <;>
          simp [hdiag 0, hdiag 1, hdiag 2, hdiag 3, h01, h03, h21, h23,
            h10, h30, h12, h32, hc5 z hz, h20, h13, h31]
      rw [hL_ij, hQ_sec, sub_self]
    have hM_fderiv_cd1 : ContDiffOn ℝ 1 (fderiv ℝ M) U :=
      hM_cd2.fderiv_of_isOpen hU_open le_rfl
    have hM_snd_zero : U.EqOn (fderiv ℝ (fderiv ℝ M)) 0 := by
      intro z hz
      ext v w
      rw [pi_eq_sum_single v, map_sum, sum_apply]
      simp only [map_smul, smul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pi_eq_sum_single w, map_sum]
      simp only [map_smul, smul_eq_mul]
      refine mul_eq_zero_of_right (v j) (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [← coordDeriv_coordDeriv_eq_sndFDeriv hU_open hM_cd2 hz i j,
        hM_sec_zero z hz i j, mul_zero]
    obtain ⟨Λ, hΛ⟩ := hU_open.exists_is_const_of_fderiv_eq_zero hU_conn
      (hM_fderiv_cd1.differentiableOn one_ne_zero) hM_snd_zero
    let N : (Fin 4 → ℝ) → ℝ := fun z ↦ M z - Λ z
    have hN_diff : DifferentiableOn ℝ N U :=
      (hM_cd2.differentiableOn two_ne_zero).sub Λ.differentiable.differentiableOn
    have hN_zero : U.EqOn (fderiv ℝ N) 0 := by
      intro z hz
      have hMd : DifferentiableAt ℝ M z :=
        ((hM_cd2 z hz).contDiffAt (hU_open.mem_nhds hz)).differentiableAt two_ne_zero
      rw [fderiv_fun_sub hMd Λ.differentiableAt, hΛ z hz, Λ.fderiv, sub_self, Pi.zero_apply]
    obtain ⟨c0, hc0⟩ := hU_open.exists_is_const_of_fderiv_eq_zero hU_conn hN_diff hN_zero
    let c : Fin 6 → ℝ := ![c0, Λ (eVec 0), Λ (eVec 1), Λ (eVec 2), Λ (eVec 3), c5]
    have hL_eq_denom : ∀ z ∈ U, L z = ricciFlatDenom c z := by
      intro z hz
      have hNz : M z - Λ z = c0 := hc0 z hz
      have hLz : L z = c0 + Λ z + Q z := by
        have hMdef : M z = L z - Q z := rfl
        linarith
      have hΛz : Λ z =
          Λ (eVec 0) * z 0 + Λ (eVec 1) * z 1 + Λ (eVec 2) * z 2 + Λ (eVec 3) * z 3 := by
        conv_lhs => rw [pi_eq_sum_single z]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, Fin.sum_univ_four]
        ring
      have hQz : Q z = c5 * (z 0 * z 2 + z 1 * z 3) := by
        simp [Q, ricciFlatDenom_def]
      rw [hLz, hΛz, hQz, ricciFlatDenom_def]
      simp [c]
      ring
    have hD_eq_ricci : ∀ z ∈ U, ricciFlatDenom c z ≠ 0 ∧ D z = ε * ricciFlatD c z := by
      intro z hz
      refine ⟨hL_eq_denom z hz ▸ hL_ne z hz, ?_⟩
      rw [hD_eq z hz, hL_eq_denom z hz, ricciFlatD_def]
    obtain ⟨z0, hz0⟩ := hU_ne
    have hPDE_eps := ricciFlatPDESystem_congr_of_isOpen hU_open
      (fun z hz ↦ (hD_eq_ricci z hz).2) hPDE
    have h195_eps := ((ricciFlatPDESystem_iff _ U).mp hPDE_eps z0 hz0).2.2.2.2.2.1
    have hD_eps_eq : ∀ w ∈ U, (fun z ↦ ε * ricciFlatD c z) w = ε * ((ricciFlatDenom c w) ^ 2)⁻¹ :=
      fun w _ ↦ by simp [ricciFlatD_def]
    rw [ricciPDE_mixed_one_eps_inv_sq hU_open (contDiff_ricciFlatDenom c).contDiffOn
      (fun z hz ↦ (hD_eq_ricci z hz).1) ε hD_eps_eq hz0,
      ricciFlatDenom_mixed_identity] at h195_eps
    have hpref : 4 * ε ^ 2 * ((ricciFlatDenom c z0) ^ 6)⁻¹ * (-3) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) (by norm_num)
      · rw [hε2]; norm_num
      · exact inv_ne_zero (pow_ne_zero 6 (hD_eq_ricci z0 hz0).1)
    have hcond : c 1 * c 3 + c 2 * c 4 - c 0 * c 5 = 0 := by
      have hmul : 4 * ε ^ 2 * ((ricciFlatDenom c z0) ^ 6)⁻¹ * (-3) *
          (c 1 * c 3 + c 2 * c 4 - c 0 * c 5) = 0 := by
        linarith [h195_eps]
      exact (mul_eq_zero.mp hmul).resolve_left hpref
    exact ⟨ε, hε, c, (ricciFlatParamCond_iff c).mpr hcond, hD_eq_ricci⟩
  · rintro ⟨ε, _, c, hc, hD_eq⟩
    exact ricciFlatPDESystem_congr_of_isOpen hU_open (fun z hz ↦ (hD_eq z hz).2.symm)
      (ricciFlatPDESystem_eps_ricciFlatD ε hU_open hc fun z hz ↦ (hD_eq z hz).1)

end Classification

/-! ### 5. Concrete Witnesses and Branch Separation -/

section Witnesses

/-- **Negative constant solution witness**: the constant function `D = -1` solves
`RicciFlatPDESystem` on all of `Fin 4 → ℝ`, yet never equals `ricciFlatD c` for any `c`. -/
theorem ricciFlatPDESystem_neg_one :
    RicciFlatPDESystem (fun _ ↦ -1) Set.univ ∧
      ¬ ∃ c : Fin 6 → ℝ, ∀ z : Fin 4 → ℝ, (-1 : ℝ) = ricciFlatD c z := by
  refine ⟨?_, ?_⟩
  · rw [ricciFlatPDESystem_iff]
    intro z _
    simp [coordDeriv_def]
  · rintro ⟨c, hc⟩
    have h0 : (-1 : ℝ) = ((ricciFlatDenom c 0) ^ 2)⁻¹ := by
      simpa [ricciFlatD_def] using hc 0
    have hnonneg : (0 : ℝ) ≤ ((ricciFlatDenom c 0) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    linarith

/-- **Non-constant positive-orthant witness**: `c = ![1, 1, 1, 0, 1, 1]` on the positive orthant
`U = {z : Fin 4 → ℝ | ∀ i, 0 < z i}` satisfies `ricciFlatParamCond c`, `RicciFlatPDESystem
(ricciFlatD c) U`, and is non-constant (`ricciFlatD c ![1, 0, 0, 0] ≠ ricciFlatD c ![0, 0, 0, 0]`).
-/
theorem exists_nonconst_ricciFlatPDESystem :
    let c : Fin 6 → ℝ := ![1, 1, 1, 0, 1, 1]
    let U : Set (Fin 4 → ℝ) := {z | ∀ i, 0 < z i}
    IsOpen U ∧ IsPreconnected U ∧ U.Nonempty ∧
      ricciFlatParamCond c ∧ (∀ z ∈ U, ricciFlatDenom c z ≠ 0) ∧
      RicciFlatPDESystem (ricciFlatD c) U ∧
      ricciFlatD c ![1, 0, 0, 0] ≠ ricciFlatD c ![0, 0, 0, 0] := by
  dsimp only
  set c : Fin 6 → ℝ := ![1, 1, 1, 0, 1, 1]
  set U : Set (Fin 4 → ℝ) := {z | ∀ i, 0 < z i}
  have hU_eq : U = Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioi (0 : ℝ)) := by
    ext z
    simp [U]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hU_conn : IsPreconnected U := by
    rw [hU_eq]
    exact isPreconnected_univ_pi fun _ ↦ isPreconnected_Ioi
  have hU_ne : U.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  have hc : ricciFlatParamCond c := by
    simp [ricciFlatParamCond_iff, c]
  have hdenom : ∀ z ∈ U, ricciFlatDenom c z ≠ 0 := by
    intro z hz
    have hge : 1 ≤ ricciFlatDenom c z := by
      rw [ricciFlatDenom_def]
      have hz0 : 0 < z 0 := hz 0
      have hz1 : 0 < z 1 := hz 1
      have hz2 : 0 < z 2 := hz 2
      have hz3 : 0 < z 3 := hz 3
      have h02 : 0 < z 0 * z 2 := mul_pos hz0 hz2
      have h13 : 0 < z 1 * z 3 := mul_pos hz1 hz3
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    linarith
  refine ⟨hU_open, hU_conn, hU_ne, hc, hdenom,
    ricciFlatPDESystem_ricciFlatD hU_open hc hdenom, ?_⟩
  simp [ricciFlatD_def, ricciFlatDenom_def, c]
  norm_num

end Witnesses

end Papers.arxiv_2305_03579

end
