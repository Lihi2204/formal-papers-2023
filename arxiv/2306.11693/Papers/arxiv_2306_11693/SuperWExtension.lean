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

public import Papers.arxiv_2306_11693.SoftCurrentAlgebra

/-!
# $\mathcal{N}=2$ Supersymmetric Extension and Fermionic OPEs of $\widetilde{W}_\infty$

This module formalizes the $\mathcal{N}=2$ supersymmetric extension of $\widetilde{W}_\infty$ in
Section 4.1 (`\label{super-w-section}`, `\eqref{structure}`, and Corollary 4.1 `\eqref{{G,G}}`,
`\eqref{G-OPE}`) of Pavel Drozdov and Taro Kimura, *Structure of deformed $w_{1+\infty}$ symmetry
and topological generalization in Celestial CFT* (`arXiv:2306.11693v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_11693.N2Sector`, `Papers.arxiv_2306_11693.n2SectorParity`,
  `Papers.arxiv_2306_11693.n2BracketCompatible`,
  `Papers.arxiv_2306_11693.n2BracketCompatible_structure`,
  `Papers.arxiv_2306_11693.halfIntegerSpin_weight_diff`: $\mathbb{Z}/2\mathbb{Z}$ parity structure
  and schematic bracket closure of the $\mathcal{N}=2$ super $\widetilde{W}_\infty$ algebra.
* `Papers.arxiv_2306_11693.fermionicOPESingularTerm`,
  `Papers.arxiv_2306_11693.fermionicOPESingular`,
  `Papers.arxiv_2306_11693.fermionicModeCoeff`,
  `Papers.arxiv_2306_11693.fermionicModeCoeff_const_eq`,
  `Papers.arxiv_2306_11693.twoDCommutatorZero_fermionicOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_fermionicOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_pos_fermionicOPESingular_add_regular`,
  `Papers.arxiv_2306_11693.twoDCommutatorRadial_fermionicOPESingular_nonempty`: singular
  fermionic OPE $G^{q_1 -}(z, \bar z) G^{q_2 +}(w, \bar w)$, exact 2D contour anticommutator
  theorems in both the origin-centered ($m + q_1 \le 0$) and radial-ordered regimes, and joint
  half-integer non-vacuity witness.

## Source correspondence

* Section 4.1 (`\label{super-w-section}`, `\eqref{structure}`, `arXiv:2306.11693v2`,
  lines 494--501): `N2Sector`, `n2SectorParity`, `n2BracketCompatible`,
  `n2BracketCompatible_structure`, `halfIntegerSpin_weight_diff`.
* Section 4.1 Corollary 4.1 (`\eqref{{G,G}}`, `\eqref{G-OPE}`, `arXiv:2306.11693v2`,
  lines 503--540): `fermionicOPESingularTerm`, `fermionicOPESingular`, `fermionicModeCoeff`,
  `fermionicModeCoeff_const_eq`, `twoDCommutatorZero_fermionicOPESingular_add_regular`,
  `twoDCommutatorRadial_fermionicOPESingular_add_regular`,
  `twoDCommutatorRadial_pos_fermionicOPESingular_add_regular`,
  `twoDCommutatorRadial_fermionicOPESingular_nonempty`.
-/

@[expose] public section

open Filter Topology MeasureTheory Metric Set Complex

namespace Papers.arxiv_2306_11693

/-! ### $\mathcal{N}=2$ supersymmetric $\widetilde{W}_\infty$ grading and fermionic OPE -/

section N2SuperW

/-- Generator sectors of the $\mathcal{N}=2$ supersymmetric $\widetilde{W}_\infty$ algebra
(`\eqref{structure}`): bosonic $\widetilde{W}_\infty$ (`W`) and $\widetilde{W}_{1+\infty}$
(`WTilde`), together with fermionic supercurrents $G^+$ (`GPlus`) and $G^-$ (`GMinus`). -/
inductive N2Sector where
  | W
  | WTilde
  | GPlus
  | GMinus
  deriving DecidableEq, Repr

/-- $\mathbb{Z}/2\mathbb{Z}$ superalgebra parity of each generator sector in `\eqref{structure}`:
$0$ for bosonic sectors (`W`, `WTilde`) and $1$ for fermionic sectors (`GPlus`, `GMinus`). -/
def n2SectorParity : N2Sector → ZMod 2
  | .W => 0
  | .WTilde => 0
  | .GPlus => 1
  | .GMinus => 1

@[simp, grind =] theorem n2SectorParity_W : n2SectorParity .W = 0 := rfl
@[simp, grind =] theorem n2SectorParity_WTilde : n2SectorParity .WTilde = 0 := rfl
@[simp, grind =] theorem n2SectorParity_GPlus : n2SectorParity .GPlus = 1 := rfl
@[simp, grind =] theorem n2SectorParity_GMinus : n2SectorParity .GMinus = 1 := rfl

/-- Schematic OPE parity compatibility (`\eqref{structure}`): the superbracket of sectors $X, Y$
has parity `n2SectorParity X + n2SectorParity Y` in `ZMod 2`. -/
def n2BracketCompatible (X Y Z : N2Sector) : Prop :=
  n2SectorParity X + n2SectorParity Y = n2SectorParity Z

/-- All seven non-vanishing schematic OPE channels in `\eqref{structure}` respect the
$\mathbb{Z}/2\mathbb{Z}$ superalgebra parity grading. -/
theorem n2BracketCompatible_structure :
    n2BracketCompatible .W .W .W ∧
    n2BracketCompatible .WTilde .WTilde .WTilde ∧
    n2BracketCompatible .GPlus .GMinus .W ∧
    n2BracketCompatible .GPlus .GMinus .WTilde ∧
    n2BracketCompatible .W .GPlus .GPlus ∧
    n2BracketCompatible .WTilde .GPlus .GPlus ∧
    n2BracketCompatible .W .GMinus .GMinus ∧
    n2BracketCompatible .WTilde .GMinus .GMinus := by
  unfold n2BracketCompatible
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> decide

/-- Half-integer conformal spin $s = r + 1/2$ ($r \in \mathbb{N}$) for the fermionic generators
$G^{q\pm}$ yields conformal weight difference $h - \bar h = r + 1/2 \notin \mathbb{Z}$. -/
theorem halfIntegerSpin_weight_diff (k : ℝ) (r : ℕ) :
    conformalWeightH k ((r : ℝ) + 1 / 2) - conformalWeightHBar k ((r : ℝ) + 1 / 2) =
      (r : ℝ) + 1 / 2 :=
  conformalWeightH_sub_conformalWeightHBar k ((r : ℝ) + 1 / 2)

/-- Single-order singular OPE kernel for the fermionic currents
$G^{q_1 -}(z, \bar z) G^{q_2 +}(w, \bar w)$ in Corollary 4.1 (`\eqref{G-OPE}`):
$(z - w)^{-1} \sum_{x=0}^p (-1)^x \binom{p}{x} (2q_1 - 1 - p)_x [2q_2 - 2 - x]_{p-x}
\bar\partial_{\bar z}^{p-x} \bar\partial_{\bar w}^x
\left(\frac{B(x) W_{\mathrm{out}}(w, \bar w) + (-1)^p \tilde B(x)
\widetilde{W}_{\mathrm{out}}(w, \bar w)}{\bar z - \bar w}\right)$. -/
noncomputable def fermionicOPESingularTerm (q₁ q₂ : ℂ) (p : ℕ)
    (B B_tilde : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) : ℂ :=
  (z - w)⁻¹ *
    ∑ x ∈ Finset.range (p + 1),
      (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
        descPoch (2 * q₂ - 2 - x) (p - x) *
        iteratedDeriv (p - x)
          (fun u ↦ iteratedDeriv x
            (fun v ↦ (B x * W_out w v + (-1 : ℂ) ^ p * B_tilde x * W_tilde_out w v) / (u - v))
            wBar)
          zBar

/-- Total singular OPE kernel of $G^{q_1 -}(z, \bar z) G^{q_2 +}(w, \bar w)$ summed over
$p \in \mathrm{pSet}$ (`\eqref{G-OPE}`). -/
noncomputable def fermionicOPESingular (q₁ q₂ : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B B_tilde : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) : ℂ :=
  ∑ p ∈ pSet,
    (κ p / 2) * fermionicOPESingularTerm q₁ q₂ p (B p) (B_tilde p) (W_out p) (W_tilde_out p)
      z zBar w wBar

theorem fermionicOPESingularTerm_def (q₁ q₂ : ℂ) (p : ℕ)
    (B B_tilde : ℕ → ℂ) (W_out W_tilde_out : ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) :
    fermionicOPESingularTerm q₁ q₂ p B B_tilde W_out W_tilde_out z zBar w wBar =
      (z - w)⁻¹ *
        ∑ x ∈ Finset.range (p + 1),
          (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
            descPoch (2 * q₂ - 2 - x) (p - x) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x
                (fun v ↦
                  (B x * W_out w v + (-1 : ℂ) ^ p * B_tilde x * W_tilde_out w v) / (u - v))
                wBar)
              zBar :=
  rfl

theorem fermionicOPESingular_def (q₁ q₂ : ℂ) (pSet : Finset ℕ) (κ : ℕ → ℂ)
    (B B_tilde : ℕ → ℕ → ℂ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
    (z zBar w wBar : ℂ) :
    fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar =
      ∑ p ∈ pSet,
        (κ p / 2) * fermionicOPESingularTerm q₁ q₂ p (B p) (B_tilde p) (W_out p) (W_tilde_out p)
          z zBar w wBar :=
  rfl

/-- Mode-dependent structure constant induced by an $x$-dependent OPE coefficient $B(x)$
(`Corollary 4.1`, relating `\eqref{G-OPE}` to `\eqref{{G,G}}`). -/
noncomputable def fermionicModeCoeff (q₁ q₂ m n : ℂ) (p : ℕ) (B : ℕ → ℂ) : ℂ :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
      descPoch (2 * q₂ - 2 - x) (p - x) *
      descPoch (m + q₁ - 1) (p - x) * descPoch (n + q₂ - 1) x * B x

theorem fermionicModeCoeff_def (q₁ q₂ m n : ℂ) (p : ℕ) (B : ℕ → ℂ) :
    fermionicModeCoeff q₁ q₂ m n p B =
      ∑ x ∈ Finset.range (p + 1),
        (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x) *
          descPoch (m + q₁ - 1) (p - x) * descPoch (n + q₂ - 1) x * B x :=
  rfl

/-- When $B(x) = c$ is independent of $x$, `fermionicModeCoeff` factors as
$c \cdot N(q_1, q_2, m, n, p)$. -/
theorem fermionicModeCoeff_const_eq (q₁ q₂ m n c : ℂ) (p : ℕ) :
    fermionicModeCoeff q₁ q₂ m n p (fun _ ↦ c) = c * structureN q₁ q₂ m n p := by
  rw [fermionicModeCoeff_def, structureN_eq_structureNAlt, structureNAlt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private noncomputable def fermionicLaurentInnerPoly (q₁ q₂ m : ℂ) (k₁ : ℤ) (p : ℕ)
    (modeSet : Finset ℤ) (G_shifted : ℕ → ℤ → ℂ) (wBar : ℂ) : ℂ :=
  ∑ x ∈ Finset.range (p + 1),
    (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
      ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) *
      ((-1 : ℂ) ^ x * ∑ r ∈ modeSet,
        descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r * wBar ^ (k₁ - p - 1 - r))

private lemma inner_fermionicTerm_gen {c wBar : ℂ} {R : ℝ} (hR : 0 < R)
    (hw0 : wBar ≠ 0) (hsep : ∀ zBar ∈ sphere c R, zBar ≠ 0 ∧ zBar ≠ wBar)
    (q₁ q₂ m : ℂ) (k₁ : ℤ) (hm : m + q₁ = (k₁ : ℂ)) (sgn : ℂ)
    (hpole : ∀ r : ℕ,
      contourResidue c R (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
        sgn * ((descPoch ((k₁ : ℂ) - 1) r / (r.factorial : ℂ)) * wBar ^ (k₁ - 1 - (r : ℤ))))
    (p : ℕ) (modeSet : Finset ℤ) (G_shifted : ℕ → ℤ → ℂ)
    {G_comb : ℕ → ℂ → ℂ}
    (hG : ∀ x : ℕ, ∀ v ≠ 0, G_comb x v = ∑ r ∈ modeSet, G_shifted x r * v ^ (-r)) :
    CircleIntegrable
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        ∑ x ∈ Finset.range (p + 1),
          (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
            descPoch (2 * q₂ - 2 - x) (p - x) *
            iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ G_comb x v / (u - v)) wBar)
              zBar) c R ∧
    contourResidue c R
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        ∑ x ∈ Finset.range (p + 1),
          (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
            descPoch (2 * q₂ - 2 - x) (p - x) *
            iteratedDeriv (p - x) (fun u ↦ iteratedDeriv x (fun v ↦ G_comb x v / (u - v)) wBar)
              zBar) =
      sgn * fermionicLaurentInnerPoly q₁ q₂ m k₁ p modeSet G_shifted wBar := by
  have hci : ∀ x ∈ Finset.range (p + 1),
      CircleIntegrable
        (fun zBar ↦ ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          (zBar ^ (k₁ - 1) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ G_comb x v / (u - v)) wBar)
              zBar)) c R := fun x hx ↦ by
    have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    exact circleIntegrable_const_mul _
      (contourResidue_mixedIteratedDeriv_eq_sum hR hsep k₁ hxp
        (contDiffAt_laurentModeSum_of_eq hw0 x (hG x))).1
  have hcongr : EqOn
      (fun zBar ↦ zBar ^ (k₁ - 1) *
        ∑ x ∈ Finset.range (p + 1),
          (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
            descPoch (2 * q₂ - 2 - x) (p - x) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ G_comb x v / (u - v)) wBar) zBar)
      (fun zBar ↦ ∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
          descPoch (2 * q₂ - 2 - x) (p - x)) *
          (zBar ^ (k₁ - 1) *
            iteratedDeriv (p - x)
              (fun u ↦ iteratedDeriv x (fun v ↦ G_comb x v / (u - v)) wBar) zBar))
      (sphere c R) := by
    intro zBar _; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨circleIntegrable_congr hR.le hcongr.symm (CircleIntegrable.fun_sum _ hci), ?_⟩
  rw [contourResidue_congr hR.le hcongr, contourResidue_finset_sum _ c R _ hci,
    fermionicLaurentInnerPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxp : x ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [contourResidue_const_mul,
    (contourResidue_mixedIteratedDeriv_eq_sum hR hsep k₁ hxp
      (contDiffAt_laurentModeSum_of_eq hw0 x (hG x))).2]
  have hderiv_g : ∀ j ∈ Finset.range (x + 1),
      iteratedDeriv j (G_comb x) wBar =
        iteratedDeriv j (fun v ↦ ∑ r ∈ modeSet, G_shifted x r * v ^ (-r)) wBar := fun j _ ↦ by
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v hv using hG x v hv
  have hterm : ∀ j ∈ Finset.range (x + 1),
      ((-1 : ℂ) ^ (p - x) * (x.choose j : ℂ) * (((p - j).factorial : ℕ) : ℂ) *
        iteratedDeriv j (G_comb x) wBar) *
        contourResidue c R
          (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(((p - j : ℕ) : ℤ)) - 1)) =
      (sgn * (-1 : ℂ) ^ (p - x) * descPoch ((k₁ : ℂ) - 1) (p - x)) *
        ((x.choose j : ℂ) * iteratedDeriv j (fun v ↦ ∑ r ∈ modeSet, G_shifted x r * v ^ (-r)) wBar *
          iteratedDeriv (x - j) (fun v : ℂ ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar) := by
    intro j hj
    have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hpole (p - j), iteratedDeriv_zpow _ (x - j) hw0, ← descPoch_def, hderiv_g j hj,
      show p - j = (p - x) + (x - j) by omega, descPoch_add_right,
      show k₁ - 1 - (((p - x + (x - j)) : ℕ) : ℤ) =
        k₁ + (x : ℤ) - (p : ℤ) - 1 - ((x - j : ℕ) : ℤ) by omega,
      show ((k₁ + (x : ℤ) - (p : ℤ) - 1 : ℤ) : ℂ) = (k₁ : ℂ) - 1 - ((p - x : ℕ) : ℂ) by
        rw [Nat.cast_sub hxp]; push_cast; ring]
    have hfac_pj : ((((p - x) + (x - j)).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_pj]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcd2 : ContDiffAt ℂ x (fun v : ℂ ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar :=
    (AnalyticAt.zpow analyticAt_id hw0).contDiffAt
  have hmul_deriv := iteratedDeriv_mul (contDiffAt_laurentModeSum modeSet (G_shifted x) hw0 x) hcd2
  change iteratedDeriv x (fun v : ℂ ↦ (∑ r ∈ modeSet, G_shifted x r * v ^ (-r)) *
      v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar =
    ∑ i ∈ Finset.range (x + 1),
      (x.choose i : ℂ) * iteratedDeriv i (fun v ↦ ∑ r ∈ modeSet, G_shifted x r * v ^ (-r)) wBar *
        iteratedDeriv (x - i) (fun v ↦ v ^ (k₁ + (x : ℤ) - (p : ℤ) - 1)) wBar at hmul_deriv
  rw [← hmul_deriv, iteratedDeriv_laurentMode_mul modeSet (G_shifted x) k₁ p x hw0, hm]
  let S := ∑ r ∈ modeSet,
    descPoch (k₁ + (x : ℤ) - (p : ℤ) - 1 - r : ℂ) x * G_shifted x r *
      wBar ^ (k₁ - (p : ℤ) - 1 - r)
  change ((-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - (p : ℂ)) x *
      descPoch (2 * q₂ - 2 - (x : ℂ)) (p - x)) *
      (sgn * (-1 : ℂ) ^ (p - x) * descPoch ((k₁ : ℂ) - 1) (p - x) * S) =
    sgn * ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - (x : ℂ)) (p - x) *
      ascPoch (2 * q₁ - 1 - (p : ℂ)) x * descPoch ((k₁ : ℂ) - 1) (p - x) * ((-1 : ℂ) ^ x * S))
  ring

private lemma circleIntegrable_fermionicInnerTerm {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m : ℂ)
    (k₁ k₂ : ℤ) (p x : ℕ) (modeSet : Finset ℤ) (G_shifted : ℕ → ℤ → ℂ) :
    CircleIntegrable
      (fun wBar ↦
        ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          (wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
            descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r *
              wBar ^ (k₁ - p - 1 - r))) 0 ε₂ := by
  have hci_sum : CircleIntegrable
      (fun wBar ↦ ∑ r ∈ modeSet,
        (descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r) *
          wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r)) 0 ε₂ :=
    CircleIntegrable.fun_sum _ fun _ _ ↦ ContinuousOn.circleIntegrable hε₂.le
      (continuousOn_const.mul fun _ hw ↦ (continuousAt_id.zpow₀ _
        (Or.inl (ne_zero_of_mem_sphere_zero_real hε₂ hw))).continuousWithinAt)
  let A_coeff : ℂ := (-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
    ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x
  refine circleIntegrable_congr hε₂.le (fun wBar hwBar ↦ ?_)
    (circleIntegrable_const_mul A_coeff hci_sum)
  dsimp only [A_coeff]
  have hw0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
  have hinner_eq :
      wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r * wBar ^ (k₁ - p - 1 - r) =
        ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r *
            wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow : wBar ^ (k₂ - 1) * wBar ^ (k₁ - (p : ℤ) - 1 - r) =
        wBar ^ (k₁ + k₂ - (p : ℤ) - 2 - r) := by
      rw [← zpow_add₀ hw0]
      congr 1
      omega
    rw [← hpow]
    ring
  rw [hinner_eq, Finset.mul_sum]

private lemma circleIntegrable_fermionicLaurentInnerPoly {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m : ℂ)
    (k₁ k₂ : ℤ) (p : ℕ) (modeSet : Finset ℤ) (G_shifted : ℕ → ℤ → ℂ) (c : ℂ) :
    CircleIntegrable
      (fun wBar ↦ c * (wBar ^ (k₂ - 1) *
        fermionicLaurentInnerPoly q₁ q₂ m k₁ p modeSet G_shifted wBar)) 0 ε₂ := by
  refine circleIntegrable_const_mul c
    (circleIntegrable_congr hε₂.le (fun wBar _ ↦ ?_)
      (CircleIntegrable.fun_sum (Finset.range (p + 1)) fun x _ ↦
        circleIntegrable_fermionicInnerTerm hε₂ q₁ q₂ m k₁ k₂ p x modeSet G_shifted))
  dsimp only [fermionicLaurentInnerPoly]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun (x : ℕ) _ ↦ by ring

private lemma middle_wBar_fermionicModeCoeff {ε₂ : ℝ} (hε₂ : 0 < ε₂) (q₁ q₂ m n : ℂ) (k₁ k₂ : ℤ)
    (hn : n + q₂ = (k₂ : ℂ)) (p : ℕ) (B B_tilde : ℕ → ℂ) (modeSet : Finset ℤ)
    (W_shifted W_tilde_shifted : ℤ → ℂ)
    (hr_mem : k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet) :
    contourResidue 0 ε₂
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          fermionicLaurentInnerPoly q₁ q₂ m k₁ p modeSet
            (fun x r ↦ B x * W_shifted r + (-1 : ℂ) ^ p * B_tilde x * W_tilde_shifted r) wBar) =
      fermionicModeCoeff q₁ q₂ m n p B * W_shifted (k₁ + k₂ - 1 - (p : ℤ)) +
        (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p B_tilde *
          W_tilde_shifted (k₁ + k₂ - 1 - (p : ℤ)) := by
  let G_shifted : ℕ → ℤ → ℂ :=
    fun x r ↦ B x * W_shifted r + (-1 : ℂ) ^ p * B_tilde x * W_tilde_shifted r
  have hcongr : EqOn
      (fun wBar ↦ wBar ^ (k₂ - 1) *
        fermionicLaurentInnerPoly q₁ q₂ m k₁ p modeSet G_shifted wBar)
      (fun wBar ↦ ∑ x ∈ Finset.range (p + 1),
        ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          (wBar ^ (k₂ - 1) * ∑ r ∈ modeSet,
            descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r *
              wBar ^ (k₁ - p - 1 - r)))
      (sphere 0 ε₂) := by
    intro wBar _; dsimp only [fermionicLaurentInnerPoly]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ∀ x : ℕ, (-1 : ℂ) ^ x * (-1 : ℂ) ^ x = 1 := fun x ↦ by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [contourResidue_congr hε₂.le hcongr,
    contourResidue_finset_sum _ 0 ε₂ _ (fun x _ ↦
      circleIntegrable_fermionicInnerTerm hε₂ q₁ q₂ m k₁ k₂ p x modeSet G_shifted),
    fermionicModeCoeff_def, fermionicModeCoeff_def, Finset.sum_mul,
    mul_assoc ((-1 : ℂ) ^ p), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [contourResidue_const_mul]
  have hcongr_r : EqOn
      (fun wBar ↦ wBar ^ (k₂ - 1) *
        ∑ r ∈ modeSet,
          descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r * wBar ^ (k₁ - p - 1 - r))
      (fun wBar ↦ ∑ r ∈ modeSet,
        (descPoch (k₁ + x - p - 1 - r : ℂ) x * G_shifted x r) * wBar ^ (k₁ + k₂ - p - 2 - r))
      (sphere 0 ε₂) := by
    intro wBar hwBar; dsimp only; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ (ne_zero_of_mem_sphere_zero_real hε₂ hwBar),
      show (k₂ - 1) + (k₁ - (p : ℤ) - 1 - r) = k₁ + k₂ - (p : ℤ) - 2 - r by omega]
  rw [contourResidue_congr hε₂.le hcongr_r, contourResidue_sum_zpow _ _ _ hε₂]
  let r₀ : ℤ := k₁ + k₂ - 1 - (p : ℤ)
  rw [Finset.sum_eq_single r₀]
  · rw [ite_eq_left (by omega : k₁ + k₂ - (p : ℤ) - 2 - r₀ = -1)]
    have hdp_eq : descPoch (k₁ + x - p - 1 - r₀ : ℂ) x = descPoch ((x : ℂ) - n - q₂) x := by
      congr 1; dsimp [r₀]; push_cast; rw [← hn]; ring
    rw [hdp_eq, descPoch_sub_self_left n q₂ x]
    dsimp [G_shifted]
    calc
      ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * descPoch (2 * q₂ - 2 - x) (p - x) *
          ascPoch (2 * q₁ - 1 - p) x * descPoch (m + q₁ - 1) (p - x) * (-1 : ℂ) ^ x) *
          ((-1 : ℂ) ^ x * descPoch (n + q₂ - 1) x *
            (B x * W_shifted r₀ + (-1 : ℂ) ^ p * B_tilde x * W_tilde_shifted r₀))
        = ((-1 : ℂ) ^ x * (-1 : ℂ) ^ x) *
            ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
              descPoch (2 * q₂ - 2 - x) (p - x) * descPoch (m + q₁ - 1) (p - x) *
              descPoch (n + q₂ - 1) x * B x * W_shifted r₀ +
              (-1 : ℂ) ^ p * ((-1 : ℂ) ^ (p - x) * (p.choose x : ℂ) *
                ascPoch (2 * q₁ - 1 - p) x * descPoch (2 * q₂ - 2 - x) (p - x) *
                descPoch (m + q₁ - 1) (p - x) * descPoch (n + q₂ - 1) x * B_tilde x) *
                W_tilde_shifted r₀) := by ring
      _ = _ := by rw [hsq x, one_mul]; ring
  · intro r _ hne
    exact ite_eq_right fun heq ↦ hne (by dsimp [r₀]; omega)
  · exact fun hnot ↦ absurd hr_mem hnot

private lemma commutatorGen_fermionicOPESingular_add_regular {R_z R_zBar ε₂ : ℝ}
    (hRz : 0 < R_z) (hRzBar : 0 < R_zBar) (hε₂ : 0 < ε₂)
    (c_zBar : ℂ → ℂ) (hc : Continuous c_zBar)
    (hsep : ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      ∀ zBar ∈ sphere (c_zBar wBar) R_zBar, zBar ≠ 0 ∧ zBar ≠ wBar)
    {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ} (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (sgn_outer sgn_pole : ℂ) (hsgn : sgn_outer * sgn_pole = -1)
    (hpole : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ r : ℕ,
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) * (zBar - wBar) ^ (-(r : ℤ) - 1)) =
        sgn_pole * ((descPoch ((k₁ : ℂ) - 1) r / (r.factorial : ℂ)) *
          wBar ^ (k₁ - 1 - (r : ℤ))))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧
        q.2.1 ∈ sphere (c_zBar q.2.2) R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (c_zBar wBar) R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    contourResidue w R_z (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          (sgn_outer * fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar +
            R_reg z zBar w wBar)))) =
      -∑ p ∈ pSet, (κ p / 2) *
        (fermionicModeCoeff q₁ q₂ m n p (B p) * W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w +
          (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p (B_tilde p) *
            W_tilde_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w) := by
  obtain ⟨hci₁, hci₂, hci₃, hvanish⟩ :=
    regular_triple_integrability_and_vanishing hRz hRzBar.le hε₂ c_zBar hc
      (fun wBar hw zBar hz ↦ (hsep wBar hw zBar hz).1) k₁ k₂ w R_reg hR_cont hR_holo
  let G_comb : ℕ → ℕ → ℂ → ℂ := fun p x v ↦
    B p x * W_out p w v + (-1 : ℂ) ^ p * B_tilde p x * W_tilde_out p w v
  let G_shifted : ℕ → ℕ → ℤ → ℂ := fun p x r ↦
    B p x * W_shifted p r w + (-1 : ℂ) ^ p * B_tilde p x * W_tilde_shifted p r w
  have hG_exp : ∀ p ∈ pSet, ∀ x : ℕ, ∀ v ≠ 0,
      G_comb p x v = ∑ r ∈ modeSet p, G_shifted p x r * v ^ (-r) := by
    intro p hp x v hv
    dsimp [G_comb, G_shifted]
    rw [hW p hp v hv, hWT p hp v hv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let C_sing : ℂ := -∑ p ∈ pSet, (κ p / 2) *
    (fermionicModeCoeff q₁ q₂ m n p (B p) * W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w +
      (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p (B_tilde p) *
        W_tilde_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w)
  have hsing_inner : ∀ z : ℂ, ∀ wBar ∈ sphere (0 : ℂ) ε₂,
      CircleIntegrable
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          (sgn_outer * fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar))
        (c_zBar wBar) R_zBar ∧
      contourResidue (c_zBar wBar) R_zBar
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          (sgn_outer *
            fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar)) =
      ∑ p ∈ pSet, ((sgn_outer * sgn_pole) * (κ p / 2) * (z - w)⁻¹) *
        fermionicLaurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (G_shifted p) wBar := by
    intro z wBar hwBar
    have hw0 : wBar ≠ 0 := ne_zero_of_mem_sphere_zero_real hε₂ hwBar
    have hpull :
        (fun zBar ↦ zBar ^ (k₁ - 1) *
          (sgn_outer *
            fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar)) =
        (fun zBar ↦ ∑ p ∈ pSet, (sgn_outer * (κ p / 2) * (z - w)⁻¹) *
          (zBar ^ (k₁ - 1) *
            ∑ x ∈ Finset.range (p + 1),
              (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
                descPoch (2 * q₂ - 2 - x) (p - x) *
                iteratedDeriv (p - x)
                  (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar)) := by
      funext zBar; rw [fermionicOPESingular_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [fermionicOPESingularTerm_def]; dsimp [G_comb]; ring
    have hci_p : ∀ p ∈ pSet, CircleIntegrable
        (fun zBar ↦ (sgn_outer * (κ p / 2) * (z - w)⁻¹) *
          (zBar ^ (k₁ - 1) *
            ∑ x ∈ Finset.range (p + 1),
              (-1 : ℂ) ^ x * (p.choose x : ℂ) * ascPoch (2 * q₁ - 1 - p) x *
                descPoch (2 * q₂ - 2 - x) (p - x) *
                iteratedDeriv (p - x)
                  (fun u ↦ iteratedDeriv x (fun v ↦ G_comb p x v / (u - v)) wBar) zBar))
        (c_zBar wBar) R_zBar := fun p hp ↦
      circleIntegrable_const_mul _
        (inner_fermionicTerm_gen hRzBar hw0 (hsep wBar hwBar) q₁ q₂ m k₁ hm sgn_pole
          (hpole wBar hwBar) p (modeSet p) (G_shifted p) (hG_exp p hp)).1
    rw [hpull]
    refine ⟨CircleIntegrable.fun_sum _ hci_p, ?_⟩
    rw [contourResidue_finset_sum pSet (c_zBar wBar) R_zBar _ hci_p]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [contourResidue_const_mul,
      (inner_fermionicTerm_gen hRzBar hw0 (hsep wBar hwBar) q₁ q₂ m k₁ hm sgn_pole
        (hpole wBar hwBar) p (modeSet p) (G_shifted p) (hG_exp p hp)).2]
    ring
  have hcongr_z : EqOn
      (fun z ↦ contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
        contourResidue (c_zBar wBar) R_zBar
          (fun zBar ↦ zBar ^ (k₁ - 1) *
            (sgn_outer *
              fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar +
              R_reg z zBar w wBar))))
      (fun z ↦ (z - w)⁻¹ * C_sing +
        contourResidue 0 ε₂ (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue (c_zBar wBar) R_zBar
            (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar)))
      (sphere w R_z) := by
    intro z hz; dsimp only
    have hcongr_w : EqOn
        (fun wBar ↦ wBar ^ (k₂ - 1) *
          contourResidue (c_zBar wBar) R_zBar
            (fun zBar ↦ zBar ^ (k₁ - 1) *
              (sgn_outer *
                fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar +
                R_reg z zBar w wBar)))
        (fun wBar ↦
          (∑ p ∈ pSet, ((sgn_outer * sgn_pole) * (κ p / 2) * (z - w)⁻¹) *
            (wBar ^ (k₂ - 1) *
              fermionicLaurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (G_shifted p) wBar)) +
          wBar ^ (k₂ - 1) *
            contourResidue (c_zBar wBar) R_zBar
              (fun zBar ↦ zBar ^ (k₁ - 1) * R_reg z zBar w wBar))
        (sphere 0 ε₂) := by
      intro wBar hwBar; dsimp only
      obtain ⟨hci_s, heq_s⟩ := hsing_inner z wBar hwBar
      have hadd_eq :
          (fun zBar ↦ zBar ^ (k₁ - 1) *
            (sgn_outer *
              fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar +
              R_reg z zBar w wBar)) =
          (fun zBar ↦ zBar ^ (k₁ - 1) *
            (sgn_outer *
              fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w wBar) +
            zBar ^ (k₁ - 1) * R_reg z zBar w wBar) := funext fun _ ↦ mul_add _ _ _
      rw [hadd_eq, contourResidue_add hci_s (hci₁ z hz wBar hwBar), mul_add, heq_s, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hci_p_w : ∀ p ∈ pSet, CircleIntegrable
        (fun wBar ↦ ((sgn_outer * sgn_pole) * (κ p / 2) * (z - w)⁻¹) *
          (wBar ^ (k₂ - 1) *
            fermionicLaurentInnerPoly q₁ q₂ m k₁ p (modeSet p) (G_shifted p) wBar)) 0 ε₂ :=
      fun p _ ↦ circleIntegrable_fermionicLaurentInnerPoly hε₂ q₁ q₂ m k₁ k₂ p (modeSet p)
        (G_shifted p) _
    rw [contourResidue_congr hε₂.le hcongr_w,
      contourResidue_add (CircleIntegrable.fun_sum _ hci_p_w) (hci₂ z hz),
      contourResidue_finset_sum pSet 0 ε₂ _ hci_p_w]
    congr 1; dsimp [C_sing]; rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [contourResidue_const_mul, hsgn,
      middle_wBar_fermionicModeCoeff hε₂ q₁ q₂ m n k₁ k₂ hn p (B p) (B_tilde p) (modeSet p)
        (fun r ↦ W_shifted p r w) (fun r ↦ W_tilde_shifted p r w) (hmem p hp)]
    ring
  have hci_inv_z : CircleIntegrable (fun z ↦ (z - w)⁻¹ * C_sing) w R_z :=
    ContinuousOn.circleIntegrable hRz.le fun z hz ↦
      (((continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.mpr (ne_center_of_mem_sphere hRz hz))).mul
          continuousAt_const).continuousWithinAt
  rw [contourResidue_congr hRz.le hcongr_z, contourResidue_add hci_inv_z hci₃, hvanish, add_zero,
    contourResidue_mul_const, contourResidue_inv_sub w hRz, one_mul]

/-- Origin-centered 2D contour anticommutator for `fermionicOPESingular + R_reg` (Corollary 4.1,
`\eqref{{G,G}}` and `\eqref{G-OPE}`): for $k_1 = m + q_1 \le 0$ and $k_2 = n + q_2 \in \mathbb{Z}$,
extracting modes around $0$ reproduces
$-\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2}
\bigl(b_{q_1, q_2, m, n}^p \widetilde{W}_{p, k_1+k_2-1-p}(w)
+ (-1)^p \tilde b_{q_1, q_2, m, n}^p \doublewidetilde{W}_{p, k_1+k_2-1-p}(w)\bigr)$. -/
theorem twoDCommutatorZero_fermionicOPESingular_add_regular {R_z ε₁ ε₂ : ℝ} (hRz : 0 < R_z)
    (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≤ 0) (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere (0 : ℂ) ε₁})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere (0 : ℂ) ε₁,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorZero R_z ε₁ ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) *
        (fermionicModeCoeff q₁ q₂ m n p (B p) * W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w +
          (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p (B_tilde p) *
            W_tilde_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w) := by
  have hε₂ : 0 < ε₂ := hε₁.trans hε₁₂
  rw [twoDCommutatorZero_def]
  refine Eq.trans ?_
    (commutatorGen_fermionicOPESingular_add_regular hRz hε₁ hε₂ (fun _ ↦ 0) continuous_const
      (fun _ hw ↦ sep_sphere_zero hε₁ (by rw [mem_sphere_zero_iff_norm] at hw; linarith))
      hm hn 1 (-1) (by norm_num)
      (fun wBar hw r ↦ contourResidue_zero_eq_neg_poch hε₁
        (by rw [mem_sphere_zero_iff_norm] at hw; linarith) hk₁ r)
      pSet κ B B_tilde w hW hWT hmem hR_cont hR_holo)
  congr 1; funext z; congr 1; funext wBar; congr 2; funext zBar; congr 2
  rw [one_mul]

/-- Radial-ordered 2D contour anticommutator for `fermionicOPESingular + R_reg` (Corollary 4.1,
`\eqref{{G,G}}` and `\eqref{G-OPE}`): valid uniformly for **all** integer and half-integer
weights with $m + q_1 = k_1 \in \mathbb{Z}$ and $n + q_2 = k_2 \in \mathbb{Z}$ (including the
MHV wedge $|m| \le q_1 - 1$ for half-integer modes $m, n \in \mathbb{Z} + \frac{1}{2}$). -/
theorem twoDCommutatorRadial_fermionicOPESingular_add_regular {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          -(fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w' wBar) +
            R_reg z zBar w' wBar) w =
      -∑ p ∈ pSet, (κ p / 2) *
        (fermionicModeCoeff q₁ q₂ m n p (B p) * W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w +
          (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p (B_tilde p) *
            W_tilde_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w) := by
  have hε₂ : 0 < ε₂ := hRzBar.trans hRε
  rw [twoDCommutatorRadial_def]
  refine Eq.trans ?_
    (commutatorGen_fermionicOPESingular_add_regular hRz hRzBar hε₂ (fun x ↦ x) continuous_id
      (fun _ hw ↦ sep_sphere_wBar hRzBar (by rw [mem_sphere_zero_iff_norm] at hw; linarith))
      hm hn (-1) 1 (by norm_num)
      (fun wBar hw r ↦ by
        have hhw : R_zBar < ‖wBar‖ := by rw [mem_sphere_zero_iff_norm] at hw; linarith
        rw [one_mul, contourResidue_wBar_zpow_mul_sub_neg_pow hRzBar hhw (k₁ - 1) r,
          ← descPoch_def, Int.cast_sub, Int.cast_one])
      pSet κ B B_tilde w hW hWT hmem hR_cont hR_holo)
  congr 1; funext z; congr 1; funext wBar; congr 2; funext zBar; congr 2
  rw [neg_one_mul]

/-- Unnegated radial-ordered 2D contour anticommutator for `fermionicOPESingular + R_reg`
(Corollary 4.1, `\eqref{{G,G}}` and `\eqref{G-OPE}`): without negating `fermionicOPESingular`,
radial-ordered integration around $\bar w$ yields
$+\sum_{p \in \mathrm{pSet}} \frac{\kappa_p}{2}
\bigl(b_{q_1, q_2, m, n}^p \widetilde{W}_{p, k_1+k_2-1-p}(w)
+ (-1)^p \tilde b_{q_1, q_2, m, n}^p \doublewidetilde{W}_{p, k_1+k_2-1-p}(w)\bigr)$. -/
theorem twoDCommutatorRadial_pos_fermionicOPESingular_add_regular
    {R_z R_zBar ε₂ : ℝ} (hRz : 0 < R_z)
    (hRzBar : 0 < R_zBar) (hRε : R_zBar < ε₂) {q₁ q₂ m n : ℂ} {k₁ k₂ : ℤ}
    (hm : m + q₁ = (k₁ : ℂ)) (hn : n + q₂ = (k₂ : ℂ))
    (pSet : Finset ℕ) (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
    {modeSet : ℕ → Finset ℤ} {W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ}
    {W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ} (w : ℂ)
    (hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r))
    (hWT : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r))
    (hmem : ∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p)
    {R_reg : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
      {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar})
    (hR_holo : ∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) :
    twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w' wBar +
            R_reg z zBar w' wBar) w =
      ∑ p ∈ pSet, (κ p / 2) *
        (fermionicModeCoeff q₁ q₂ m n p (B p) * W_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w +
          (-1 : ℂ) ^ p * fermionicModeCoeff q₁ q₂ m n p (B_tilde p) *
            W_tilde_shifted p (k₁ + k₂ - 1 - (p : ℤ)) w) := by
  have hneg := twoDCommutatorRadial_fermionicOPESingular_add_regular hRz hRzBar hRε hm hn
    pSet (fun p ↦ -κ p) B B_tilde w hW hWT hmem hR_cont hR_holo
  have hfn :
      (fun z zBar w' wBar ↦
        -(fermionicOPESingular q₁ q₂ pSet (fun p ↦ -κ p) B B_tilde W_out W_tilde_out
            z zBar w' wBar) +
          R_reg z zBar w' wBar) =
      (fun z zBar w' wBar ↦
        fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w' wBar +
          R_reg z zBar w' wBar) := by
    funext z zBar w' wBar
    simp only [fermionicOPESingular_def, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hfn] at hneg
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Joint non-vacuity witness for `twoDCommutatorRadial_fermionicOPESingular_add_regular` and
`twoDCommutatorRadial_pos_fermionicOPESingular_add_regular` at half-integer conformal weights
$(q_1, q_2, m, n) = (3/2, 5/2, -1/2, 1/2)$ ($k_1 = 1, k_2 = 3$) with nonzero coupling $\kappa$,
nonzero structure coefficients $B, \tilde B$, nonzero Laurent output currents
$W_{\mathrm{out}}, \widetilde{W}_{\mathrm{out}}$, and nonzero regular remainder
$R_{\mathrm{reg}}$, producing a nonzero 2D contour anticommutator. -/
theorem twoDCommutatorRadial_fermionicOPESingular_nonempty :
    ∃ (R_z R_zBar ε₂ : ℝ) (q₁ q₂ m n : ℂ) (k₁ k₂ : ℤ)
      (pSet : Finset ℕ) (κ : ℕ → ℂ) (B B_tilde : ℕ → ℕ → ℂ)
      (modeSet : ℕ → Finset ℤ) (W_out W_tilde_out : ℕ → ℂ → ℂ → ℂ)
      (W_shifted W_tilde_shifted : ℕ → ℤ → ℂ → ℂ) (w : ℂ)
      (R_reg : ℂ → ℂ → ℂ → ℂ → ℂ),
      q₁ = 3 / 2 ∧ q₂ = 5 / 2 ∧ m = -1 / 2 ∧ n = 1 / 2 ∧
      k₁ = 1 ∧ k₂ = 3 ∧
      0 < R_z ∧ 0 < R_zBar ∧ R_zBar < ε₂ ∧
      m + q₁ = (k₁ : ℂ) ∧ n + q₂ = (k₂ : ℂ) ∧
      pSet.Nonempty ∧
      (∀ p ∈ pSet, κ p ≠ 0) ∧
      (∀ p ∈ pSet, ∀ x ∈ Finset.range (p + 1), B p x ≠ 0 ∧ B_tilde p x ≠ 0) ∧
      (∀ p ∈ pSet, ∀ wBar ≠ 0,
        W_out p w wBar = ∑ r ∈ modeSet p, W_shifted p r w * wBar ^ (-r)) ∧
      (∀ p ∈ pSet, ∀ wBar ≠ 0,
        W_tilde_out p w wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r w * wBar ^ (-r)) ∧
      (∀ p ∈ pSet, k₁ + k₂ - 1 - (p : ℤ) ∈ modeSet p) ∧
      (∀ p ∈ pSet, ∀ wBar ≠ 0, W_out p w wBar ≠ 0 ∧ W_tilde_out p w wBar ≠ 0) ∧
      ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 w q.2.2)
        {q | q.1 ∈ sphere w R_z ∧ q.2.2 ∈ sphere (0 : ℂ) ε₂ ∧ q.2.1 ∈ sphere q.2.2 R_zBar} ∧
      (∀ wBar ∈ sphere (0 : ℂ) ε₂, ∀ zBar ∈ sphere wBar R_zBar,
        DifferentiableOn ℂ (fun z ↦ R_reg z zBar w wBar) (closedBall w R_z)) ∧
      (∀ z zBar w' wBar, R_reg z zBar w' wBar ≠ 0) ∧
      twoDCommutatorRadial R_z R_zBar ε₂ k₁ k₂
        (fun z zBar w' wBar ↦
          -(fermionicOPESingular q₁ q₂ pSet κ B B_tilde W_out W_tilde_out z zBar w' wBar) +
            R_reg z zBar w' wBar) w ≠ 0 := by
  let pSet : Finset ℕ := {0, 1}
  let κ : ℕ → ℂ := fun _ ↦ 2
  let B : ℕ → ℕ → ℂ := fun _ _ ↦ 1
  let B_tilde : ℕ → ℕ → ℂ := fun _ _ ↦ -2
  let modeSet : ℕ → Finset ℤ := fun p ↦ {(1 : ℤ) + 3 - 1 - (p : ℤ)}
  let W_shifted : ℕ → ℤ → ℂ → ℂ := fun _ _ _ ↦ 1
  let W_tilde_shifted : ℕ → ℤ → ℂ → ℂ := fun _ _ _ ↦ 1
  let W_out : ℕ → ℂ → ℂ → ℂ := fun p w' wBar ↦
    ∑ r ∈ modeSet p, W_shifted p r w' * wBar ^ (-r)
  let W_tilde_out : ℕ → ℂ → ℂ → ℂ := fun p w' wBar ↦
    ∑ r ∈ modeSet p, W_tilde_shifted p r w' * wBar ^ (-r)
  let R_reg : ℂ → ℂ → ℂ → ℂ → ℂ := fun _ _ _ _ ↦ 1
  have hW : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_out p 0 wBar = ∑ r ∈ modeSet p, W_shifted p r 0 * wBar ^ (-r) := fun _ _ _ _ ↦ rfl
  have hWT : ∀ p ∈ pSet, ∀ wBar ≠ 0,
      W_tilde_out p 0 wBar = ∑ r ∈ modeSet p, W_tilde_shifted p r 0 * wBar ^ (-r) :=
    fun _ _ _ _ ↦ rfl
  have hmem : ∀ p ∈ pSet, (1 : ℤ) + 3 - 1 - (p : ℤ) ∈ modeSet p :=
    fun p _ ↦ Finset.mem_singleton_self _
  have hR_cont : ContinuousOn (fun q : ℂ × ℂ × ℂ ↦ R_reg q.1 q.2.1 0 q.2.2)
      {q | q.1 ∈ sphere (0 : ℂ) 1 ∧ q.2.2 ∈ sphere (0 : ℂ) 2 ∧
        q.2.1 ∈ sphere q.2.2 1} := continuousOn_const
  have hR_holo : ∀ wBar ∈ sphere (0 : ℂ) 2, ∀ zBar ∈ sphere wBar 1,
      DifferentiableOn ℂ (fun z ↦ R_reg z zBar 0 wBar) (closedBall 0 1) :=
    fun _ _ _ _ ↦ differentiableOn_const 1
  refine ⟨1, 1, 2, 3 / 2, 5 / 2, -1 / 2, 1 / 2, 1, 3,
    pSet, κ, B, B_tilde, modeSet, W_out, W_tilde_out, W_shifted, W_tilde_shifted, 0, R_reg,
    rfl, rfl, rfl, rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨0, by simp [pSet]⟩,
    fun _ _ ↦ two_ne_zero,
    fun _ _ _ _ ↦ ⟨one_ne_zero, by norm_num⟩,
    hW, hWT, hmem,
    fun p _ wBar hwBar ↦
      ⟨by
        simp only [W_out, modeSet, W_shifted, Finset.sum_singleton, one_mul]
        exact zpow_ne_zero _ hwBar,
      by
        simp only [W_tilde_out, modeSet, W_tilde_shifted, Finset.sum_singleton, one_mul]
        exact zpow_ne_zero _ hwBar⟩,
    hR_cont, hR_holo, fun _ _ _ _ ↦ one_ne_zero, ?_⟩
  rw [twoDCommutatorRadial_fermionicOPESingular_add_regular
    (by norm_num) (by norm_num) (by norm_num)
    (m := (-1 / 2 : ℂ)) (n := (1 / 2 : ℂ))
    (by norm_num) (by norm_num)
    pSet κ B B_tilde 0 hW hWT hmem hR_cont hR_holo]
  simp only [pSet, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  change -(
    (κ 0 / 2) * (fermionicModeCoeff (3 / 2) (5 / 2) (-1 / 2) (1 / 2) 0 (fun _ ↦ 1) * 1 +
      (-1 : ℂ) ^ 0 * fermionicModeCoeff (3 / 2) (5 / 2) (-1 / 2) (1 / 2) 0 (fun _ ↦ -2) * 1) +
    (κ 1 / 2) * (fermionicModeCoeff (3 / 2) (5 / 2) (-1 / 2) (1 / 2) 1 (fun _ ↦ 1) * 1 +
      (-1 : ℂ) ^ 1 * fermionicModeCoeff (3 / 2) (5 / 2) (-1 / 2) (1 / 2) 1 (fun _ ↦ -2) * 1)) ≠ 0
  rw [fermionicModeCoeff_const_eq, fermionicModeCoeff_const_eq,
    fermionicModeCoeff_const_eq, fermionicModeCoeff_const_eq,
    structureN_zero, structureN_one]
  norm_num [κ]

end N2SuperW

end Papers.arxiv_2306_11693
