module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Geometric properties for a
   class of deformed trace functions", arXiv:2307.13097, https://arxiv.org/abs/2307.13097, DOI:
   https://doi.org/10.1007/s43034-024-00353-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13097.MainTheoremCases
public import Papers.arxiv_2307_13097.SymmetryAndConcavity

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Section 4 (Part 2): Main Theorem, Generalised Upsilon Corollary, and Duality

Formalization of the remaining cases and unified five-regime concavity and convexity theorems for
$\varphi^L_{p,q}(A)$, the scaling-limit transfer to the generalised Carlen–Lieb functional
$\Upsilon^K_{p,s}(A) = \mathrm{Re}\,\mathrm{tr}((K + H^* A^p H)^s)$ across all five parameter
regimes, the $(p, s) \leftrightarrow (-p, -s)$ inversion duality at $K = 0$, and non-commuting
$2 \times 2$ positive definite witnesses in Section 4 (`lines 470–609`) of Frank Hansen,
*Geometric properties for a class of deformed trace functions* (`arXiv:2307.13097v5`,
`main.tex`), proved under standard Lean axioms over an `RCLike`
scalar field `𝕜`.

## Main declarations

- **Main theorem for $\varphi^L_{p,q}(A)$**: `concaveOn_phiTraceFun_first`,
  `convexOn_phiTraceFun_third`, `concaveOn_phiTraceFun_main`, `convexOn_phiTraceFun_main`.
- **Scaling limits and corollary for $\Upsilon^K_{p,s}(A)$**: `upsilonTraceFun_zero_exp_right`,
  `upsilonTraceFun_zero_exp_left`, `upsilonTraceFun_smul_sq_smul`,
  `tendsto_mul_phiTraceFun_upsilonTraceFun_nhdsGT_zero`,
  `tendsto_mul_phiTraceFun_upsilonTraceFun_atTop`, `concaveOn_upsilonTraceFun_first`,
  `concaveOn_upsilonTraceFun_first_mul`, `concaveOn_upsilonTraceFun_second`,
  `concaveOn_upsilonTraceFun_second_mul`, `convexOn_upsilonTraceFun_first`,
  `convexOn_upsilonTraceFun_second`, `convexOn_upsilonTraceFun_third`,
  `concaveOn_upsilonTraceFun_main`, `convexOn_upsilonTraceFun_main`.
- **Inversion duality at $K = 0$ and $2 \times 2$ witnesses**: `upsilonTraceFun_zero_neg_neg`,
  `forall_isUnit_concaveOn_upsilonTraceFun_zero_neg_iff`,
  `forall_isUnit_convexOn_upsilonTraceFun_zero_neg_iff`,
  `main_theorem_nonvacuous_witness_fin_two`, `upsilon_corollary_nonvacuous_witness_fin_two`.

## Source correspondence

- Section 4 (`lines 472–546`),
  `\label{Main theorem, second statement}`: `concaveOn_phiTraceFun_first`,
  `concaveOn_phiTraceFun_second`, `convexOn_phiTraceFun_third`, `convexOn_phiTraceFun_fourth`,
  `convexOn_phiTraceFun_fifth`, `concaveOn_phiTraceFun_main`, `convexOn_phiTraceFun_main`.
- Section 4.1 (`lines 561–590`),
  `\label{second convexity case}`: `tendsto_mul_phiTraceFun_upsilonTraceFun_nhdsGT_zero`,
  `tendsto_mul_phiTraceFun_upsilonTraceFun_atTop`, `concaveOn_upsilonTraceFun_first`,
  `concaveOn_upsilonTraceFun_first_mul`, `concaveOn_upsilonTraceFun_second`,
  `concaveOn_upsilonTraceFun_second_mul`, `convexOn_upsilonTraceFun_first`,
  `convexOn_upsilonTraceFun_second`, `convexOn_upsilonTraceFun_third`,
  `concaveOn_upsilonTraceFun_main`, `convexOn_upsilonTraceFun_main`.
- Section 4.1 (`lines 592–593`), $K = 0$ counterpart duality $(p, s) \leftrightarrow (-p, -s)$:
  `upsilonTraceFun_zero_neg_neg`, `forall_isUnit_concaveOn_upsilonTraceFun_zero_neg_iff`,
  `forall_isUnit_convexOn_upsilonTraceFun_zero_neg_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Private analytical and scaling helpers -/

section Helpers

private lemma concaveOn_real_of_tendsto {ι α : Type*} [AddCommMonoid α] [SMul ℝ α]
    {l : Filter ι} [l.NeBot] {F : ι → α → ℝ} {f : α → ℝ} {s : Set α}
    (hF : ∀ᶠ i in l, ConcaveOn ℝ s (F i))
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) : ConcaveOn ℝ s f := by
  rw [← neg_convexOn_iff]
  exact TauCeti.convexOn_of_tendsto (hF.mono fun _ hi ↦ neg_convexOn_iff.mpr hi)
    fun x hx ↦ (hf x hx).neg

section NoDecidableEq

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma continuous_re_trace : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp continuous_id.matrix_trace

end NoDecidableEq

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_det_of_isUnit {M : Matrix n n 𝕜} (hM : IsUnit M) : IsUnit M.det :=
  (isUnit_iff_isUnit_det M).mp hM

private lemma mulVec_injective_of_isUnit {M : Matrix n n 𝕜} (hM : IsUnit M) :
    Function.Injective M.mulVec := fun x y hxy ↦ by
  simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hM)] using
    congrArg M⁻¹.mulVec hxy

private lemma norm_inv_smul_add_one_le_one (H : Matrix n n 𝕜) : ‖(‖H‖ + 1)⁻¹ • H‖ ≤ 1 := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hc : 0 < ‖H‖ + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (inv_mul_le_iff₀ hc).mpr (by linarith)

private lemma posSemidef_smul_rpow {M : Matrix n n 𝕜} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (s : ℝ) : (c • M) ^ s = c ^ s • M ^ s := by
  have hcM : (c • M).PosSemidef := hM.smul hc
  rw [CFC.rpow_eq_cfc_real hcM.nonneg, CFC.rpow_eq_cfc_real hM.nonneg,
    ← cfc_comp_const_mul c (fun x : ℝ ↦ x ^ s) M
      ((M.finite_real_spectrum.image _).continuousOn _) hM.isHermitian.isSelfAdjoint,
    ← cfc_const_mul (c ^ s) (fun x : ℝ ↦ x ^ s) M (M.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg hM.nonneg hx)

omit [Fintype n] [DecidableEq n] in
private lemma convexOn_posDef_mul_comp_smul {g : Matrix n n 𝕜 → ℝ} {c t : ℝ} (hc : 0 ≤ c)
    (ht : 0 < t) (hg : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} g) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ c * g (t • A)) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hineq := hg.2 (hA₁.smul ht) (hA₂.smul ht) ha hb hab
  rw [← show t • (a • A₁ + b • A₂) = a • (t • A₁) + b • (t • A₂) by
    rw [smul_add, smul_comm t a, smul_comm t b]] at hineq
  simpa only [smul_eq_mul, mul_add, mul_left_comm c] using mul_le_mul_of_nonneg_left hineq hc

private lemma tendsto_rpow_of_pos {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {M : Matrix n n 𝕜} {s : ℝ} (hs : 0 < s) (hF : ∀ᶠ i in l, (F i).PosSemidef)
    (hM : M.PosSemidef) (hlim : Tendsto F l (𝓝 M)) :
    Tendsto (fun i ↦ (F i) ^ s) l (𝓝 (M ^ s)) := by
  set g : ℝ → ℝ := fun x ↦ max x 0 ^ s
  have hg : Continuous g := (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hs.le
  have hcfc_eq : ∀ {X : Matrix n n 𝕜}, X.PosSemidef → X ^ s = cfc g X := fun {X} hX ↦ by
    rw [CFC.rpow_eq_cfc_real hX.nonneg]
    exact cfc_congr fun x hx ↦ by simp [g, max_eq_left (spectrum_nonneg_of_nonneg hX.nonneg hx)]
  have hwithin : Tendsto F l (𝓝[{X : Matrix n n 𝕜 | X.IsHermitian}] M) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hF.mono fun _ hi ↦ hi.isHermitian⟩
  rw [hcfc_eq hM]
  exact (((TauCeti.continuousOn_matrix_cfc hg).continuousWithinAt hM.isHermitian).tendsto.comp
    hwithin).congr' (hF.mono fun _ hi ↦ (hcfc_eq hi).symm)

private lemma tendsto_rpow_of_posDef {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {P : Matrix n n 𝕜} (s : ℝ) (hF : ∀ᶠ i in l, (F i).PosDef) (hP : P.PosDef)
    (hlim : Tendsto F l (𝓝 P)) : Tendsto (fun i ↦ (F i) ^ s) l (𝓝 (P ^ s)) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hcinv : ContinuousAt Ring.inverse P.det := by
      rw [Ring.inverse_eq_inv']
      exact NormedField.continuousAt_inv.mpr (isUnit_det_of_isUnit hP.isUnit).ne_zero
    have hpow_lim := tendsto_rpow_of_pos (neg_pos.mpr hs) (hF.mono fun _ hi ↦ hi.inv.posSemidef)
      hP.inv.posSemidef ((continuousAt_matrix_inv P hcinv).tendsto.comp hlim)
    rw [show P ^ s = (P⁻¹) ^ (-s) by conv_lhs => rw [← neg_neg s]; exact hP.rpow_neg (-s)]
    refine hpow_lim.congr' (hF.mono fun i hi ↦ ?_)
    dsimp only; conv_rhs => rw [← neg_neg s]
    exact (hi.rpow_neg (-s)).symm
  · rw [CFC.rpow_zero P hP.posSemidef.nonneg]
    exact tendsto_const_nhds.congr'
      (hF.mono fun _ hi ↦ (CFC.rpow_zero _ hi.posSemidef.nonneg).symm)
  · exact tendsto_rpow_of_pos hs (hF.mono fun _ hi ↦ hi.posSemidef) hP.posSemidef hlim

end Helpers

/-! ### Complete main theorem for $\varphi^L_{p,q}$ -/

section MainTheoremPhi

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma concaveOn_phiTraceFun_first_lt_one {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hL : (-L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  by_cases hq : 1 - p ≤ q
  · exact concaveOn_phiTraceFun_case_a1 hp0 hp1 hL hH hq hq1
  · push Not at hq
    have hLh : L.IsHermitian := neg_neg L ▸ hL.isHermitian.neg
    have hpL : ((p - 1) • L).PosSemidef := by
      rw [show (p - 1) • L = (1 - p) • (-L) by rw [smul_neg, ← neg_smul, neg_sub]]
      exact hL.smul (sub_nonneg.mpr hp1.le)
    exact concaveOn_phiTraceFun_of_le_one_sub hLh hp0 hp1 hpL hH hq0 hq.le

/-- Concavity of $\varphi^L_{p,q}$ on the positive definite cone when $0 \le p \le 1$, $L \le 0$
(i.e. $(-L)$ is positive semidefinite), $\|H\| \le 1$, and $0 \le q \le 1$. -/
theorem concaveOn_phiTraceFun_first {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : (-L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hp1.eq_or_lt with rfl | hp_lt
  · refine concaveOn_real_of_tendsto (l := 𝓝[<] (1 : ℝ))
      (F := fun p' A ↦ phiTraceFun L H p' q A) ?_ fun A hA ↦
        tendsto_phiTraceFun_nhdsLT_one hL hH q hA
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, by norm_num, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
    filter_upwards [hmem] with p' hp'
    exact concaveOn_phiTraceFun_first_lt_one hp'.1.le hp'.2 hL hH hq0 hq1
  · exact concaveOn_phiTraceFun_first_lt_one hp0 hp_lt hL hH hq0 hq1

private lemma convexOn_phiTraceFun_third_lt_one {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hL : (-L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q < 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  set p' : ℝ := 2 - p
  have hp'1 : 1 < p' := by dsimp [p']; linarith
  have hp'2 : p' ≤ 2 := by dsimp [p']; linarith
  have h1p' : 1 - p' < 0 := by dsimp [p']; linarith
  have hqp' : 0 < q / (1 - p') := div_pos_of_neg_of_neg hq h1p'
  have hp'L : ((p' - 1) • (-L)).PosSemidef := hL.smul (by dsimp [p']; linarith)
  have hrefl := convexOn_phiTraceFun_two_sub_of_sum hp'1.ne' hqp'
    (fun H' hH' ↦ convexOn_phiTraceFun_fourth hp'1.le hp'2 PosSemidef.zero hH' hq.le)
    hL.isHermitian hp'L hH
  simpa only [neg_neg, show 2 - p' = p by dsimp [p']; ring] using hrefl

/-- Convexity of $\varphi^L_{p,q}$ on the positive definite cone when $0 \le p \le 1$, $L \le 0$
(i.e. $(-L)$ is positive semidefinite), $\|H\| \le 1$, and $q \le 0$. -/
theorem convexOn_phiTraceFun_third {L H : Matrix n n 𝕜} {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hL : (-L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≤ 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hq.eq_or_lt with rfl | hq_neg
  · have hLh : L.IsHermitian := neg_neg L ▸ hL.isHermitian.neg
    have hpL : ((p - 1) • L).PosSemidef := by
      rw [show (p - 1) • L = (1 - p) • (-L) by rw [smul_neg, ← neg_smul, neg_sub]]
      exact hL.smul (sub_nonneg.mpr hp1)
    exact (convexOn_const (Fintype.card n : ℝ) TauCeti.convex_setOfPred_posDef).congr fun A hA ↦
      (phiTraceFun_zero_right hLh hpL hH hA).symm
  rcases hp1.eq_or_lt with rfl | hp_lt
  · refine TauCeti.convexOn_of_tendsto (l := 𝓝[<] (1 : ℝ))
      (F := fun p' A ↦ phiTraceFun L H p' q A) ?_ fun A hA ↦
        tendsto_phiTraceFun_nhdsLT_one hL hH q hA
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, by norm_num, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
    filter_upwards [hmem] with p' hp'
    exact convexOn_phiTraceFun_third_lt_one hp'.1.le hp'.2 hL hH hq_neg
  · exact convexOn_phiTraceFun_third_lt_one hp0 hp_lt hL hH hq_neg

/-- Combined concavity theorem for $\varphi^L_{p,q}$ on the positive definite cone: for any
contraction $H$ ($\|H\| \le 1$) and $0 \le q \le 1$, $\varphi^L_{p,q}$ is concave whenever either
($0 \le p \le 1$ and $L \le 0$) or ($1 \le p \le 2$ and $L \ge 0$). -/
theorem concaveOn_phiTraceFun_main {L H : Matrix n n 𝕜} {p q : ℝ} (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hregime : (0 ≤ p ∧ p ≤ 1 ∧ (-L).PosSemidef) ∨ (1 ≤ p ∧ p ≤ 2 ∧ L.PosSemidef)) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hregime with ⟨hp0, hp1, hL⟩ | ⟨hp1, hp2, hL⟩
  · exact concaveOn_phiTraceFun_first hp0 hp1 hL hH hq0 hq1
  · exact concaveOn_phiTraceFun_second hp1 hp2 hL hH hq0 hq1

/-- Combined convexity theorem for $\varphi^L_{p,q}$ on the positive definite cone: for any
contraction $H$ ($\|H\| \le 1$), $\varphi^L_{p,q}$ is convex whenever ($0 \le p \le 1$, $L \le 0$,
and $q \le 0$), ($1 \le p \le 2$, $L \ge 0$, and $q \le 0$), or ($2 \le p \le 3$, $L \ge 0$, and
$1 \le q$). -/
theorem convexOn_phiTraceFun_main {L H : Matrix n n 𝕜} {p q : ℝ} (hH : ‖H‖ ≤ 1)
    (hregime :
      (0 ≤ p ∧ p ≤ 1 ∧ (-L).PosSemidef ∧ q ≤ 0) ∨
      (1 ≤ p ∧ p ≤ 2 ∧ L.PosSemidef ∧ q ≤ 0) ∨
      (2 ≤ p ∧ p ≤ 3 ∧ L.PosSemidef ∧ 1 ≤ q)) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  rcases hregime with ⟨hp0, hp1, hL, hq⟩ | ⟨hp1, hp2, hL, hq⟩ | ⟨hp2, hp3, hL, hq⟩
  · exact convexOn_phiTraceFun_third hp0 hp1 hL hH hq
  · exact convexOn_phiTraceFun_fourth hp1 hp2 hL hH hq
  · exact convexOn_phiTraceFun_fifth hp2 hp3 hL hH hq

end MainTheoremPhi

/-! ### Scaling limits and five-regime corollary for $\Upsilon^K_{p,s}$ -/

section UpsilonCorollary

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- At $s = 0$, $\Upsilon^K_{p,0}(A) = \mathrm{card}(n)$ for every positive semidefinite $K$,
matrix $H$, exponent $p$, and positive definite $A$. -/
theorem upsilonTraceFun_zero_exp_right {K H A : Matrix n n 𝕜} (hK : K.PosSemidef) (p : ℝ)
    (hA : A.PosDef) :
    upsilonTraceFun K H p 0 A = Fintype.card n := by
  have hM : (K + Hᴴ * A ^ p * H).PosSemidef :=
    hK.add ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
  rw [upsilonTraceFun_apply, CFC.rpow_zero _ hM.nonneg, trace_one, RCLike.natCast_re]

/-- At $p = 0$, $\Upsilon^K_{0,s}(A) = \mathrm{Re}\,\mathrm{tr}((K + H^* H)^s)$ is independent of
positive definite $A$. -/
theorem upsilonTraceFun_zero_exp_left (K H : Matrix n n 𝕜) (s : ℝ) {A : Matrix n n 𝕜}
    (hA : A.PosDef) :
    upsilonTraceFun K H 0 s A = RCLike.re ((K + Hᴴ * H) ^ s).trace := by
  rw [upsilonTraceFun_apply, CFC.rpow_zero A hA.posSemidef.nonneg, Matrix.mul_one]

/-- Joint quadratic-linear scaling of $\Upsilon^K_{p,s}$ in $(K, H)$: for $K \ge 0$, real $c$,
and $A > 0$, $\Upsilon^{c^2 K}_{c H, p, s}(A) = (c^2)^s \Upsilon^K_{p,s}(A)$. -/
theorem upsilonTraceFun_smul_sq_smul {K : Matrix n n 𝕜} (hK : K.PosSemidef) (H : Matrix n n 𝕜)
    (c p s : ℝ) {A : Matrix n n 𝕜} (hA : A.PosDef) :
    upsilonTraceFun (c ^ 2 • K) (c • H) p s A = (c ^ 2) ^ s * upsilonTraceFun K H p s A := by
  have hM : (K + Hᴴ * A ^ p * H).PosSemidef :=
    hK.add ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
  have hscale : c ^ 2 • K + (c • H)ᴴ * A ^ p * (c • H) = c ^ 2 • (K + Hᴴ * A ^ p * H) := by
    rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, ← sq, ← smul_add]
  rw [upsilonTraceFun_apply, upsilonTraceFun_apply, hscale,
    posSemidef_smul_rpow hM (sq_nonneg c) s, trace_smul, RCLike.smul_re]

private lemma tendsto_mul_phiTraceFun_upsilonTraceFun_of_filter {p : ℝ} {l : Filter ℝ}
    (ht_pos : ∀ᶠ t in l, 0 < t) (ht_lim : Tendsto (fun t : ℝ ↦ t ^ (-p)) l (𝓝 0))
    {K H A : Matrix n n 𝕜} (hK : K.PosSemidef) (hH : ‖H‖ ≤ 1) (hp : p ≠ 0) (s : ℝ)
    (hA : A.PosDef) (hpos : (K + Hᴴ * A ^ p * H).PosDef) :
    Tendsto
      (fun t : ℝ ↦ t ^ (-(p * s)) * phiTraceFun (t ^ p • (p⁻¹ • K)) H (p + 1) (p * s) (t • A))
      l (𝓝 (upsilonTraceFun K H p s A)) := by
  set L : Matrix n n 𝕜 := p⁻¹ • K
  have hLh : L.IsHermitian := hK.isHermitian.smul (IsSelfAdjoint.all p⁻¹)
  have hp1_ne : p + 1 ≠ 1 := by intro h; apply hp; linarith
  have hpL_eq : ((p + 1) - 1) • L = K := by
    dsimp only [L]
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hpL : (((p + 1) - 1) • L).PosSemidef := hpL_eq ▸ hK
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  set F : ℝ → Matrix n n 𝕜 := fun t ↦ t ^ (-p) • (1 - Hᴴ * H) + K + Hᴴ * A ^ p * H
  have hF_pd : ∀ᶠ t in l, (F t).PosDef := ht_pos.mono fun t ht ↦ by
    dsimp only [F]
    rw [show t ^ (-p) • (1 - Hᴴ * H) + K + Hᴴ * A ^ p * H =
        (K + Hᴴ * A ^ p * H) + t ^ (-p) • (1 - Hᴴ * H) by abel]
    exact hpos.add_posSemidef (h1H.smul (Real.rpow_nonneg ht.le (-p)))
  have hF_lim : Tendsto F l (𝓝 (K + Hᴴ * A ^ p * H)) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ (-p) • (1 - Hᴴ * H)) l (𝓝 0) := by
      simpa only [zero_smul] using ht_lim.smul_const (1 - Hᴴ * H)
    simpa only [F, zero_add] using (h0.add_const K).add_const (Hᴴ * A ^ p * H)
  have htr_lim : Tendsto (fun t : ℝ ↦ RCLike.re ((F t) ^ s).trace) l
      (𝓝 (upsilonTraceFun K H p s A)) := by
    rw [upsilonTraceFun_apply]
    exact continuous_re_trace.continuousAt.tendsto.comp
      (tendsto_rpow_of_posDef s hF_pd hpos hF_lim)
  refine htr_lim.congr' (ht_pos.mono fun t ht ↦ ?_)
  dsimp only
  have hsc := mul_phiTraceFun_smul_left_smul hLh hp1_ne hpL hH (p * s) hA ht
  rw [show (p + 1) - 1 = p by ring, show 1 - (p + 1) = -p by ring,
    show p * s / p = s by exact mul_div_cancel_left₀ s hp,
    show p • L = K by simpa only [add_sub_cancel_right] using hpL_eq] at hsc
  rw [hsc, psiTraceFun_apply]

/-- As $t \to 0^+$, $t^{-p s} \varphi^{t^p p^{-1} K}_{p+1, p s}(t A)$ converges to
$\Upsilon^K_{p,s}(A)$ when $p < 0$, $K \ge 0$, $\|H\| \le 1$, $A > 0$, and
$K + H^* A^p H > 0$. -/
theorem tendsto_mul_phiTraceFun_upsilonTraceFun_nhdsGT_zero {K H A : Matrix n n 𝕜}
    (hK : K.PosSemidef) (hH : ‖H‖ ≤ 1) {p : ℝ} (hp : p < 0) (s : ℝ) (hA : A.PosDef)
    (hpos : (K + Hᴴ * A ^ p * H).PosDef) :
    Tendsto
      (fun t : ℝ ↦ t ^ (-(p * s)) * phiTraceFun (t ^ p • (p⁻¹ • K)) H (p + 1) (p * s) (t • A))
      (𝓝[>] 0) (𝓝 (upsilonTraceFun K H p s A)) := by
  have hnp : 0 < -p := neg_pos.mpr hp
  have ht_lim : Tendsto (fun t : ℝ ↦ t ^ (-p)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t ^ (-p)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hnp.ne'] using
        (Real.continuousAt_rpow_const 0 (-p) (Or.inr hnp.le)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_mul_phiTraceFun_upsilonTraceFun_of_filter self_mem_nhdsWithin ht_lim hK hH hp.ne
    s hA hpos

/-- As $t \to +\infty$, $t^{-p s} \varphi^{t^p p^{-1} K}_{p+1, p s}(t A)$ converges to
$\Upsilon^K_{p,s}(A)$ when $0 < p$, $K \ge 0$, $\|H\| \le 1$, $A > 0$, and
$K + H^* A^p H > 0$. -/
theorem tendsto_mul_phiTraceFun_upsilonTraceFun_atTop {K H A : Matrix n n 𝕜}
    (hK : K.PosSemidef) (hH : ‖H‖ ≤ 1) {p : ℝ} (hp : 0 < p) (s : ℝ) (hA : A.PosDef)
    (hpos : (K + Hᴴ * A ^ p * H).PosDef) :
    Tendsto
      (fun t : ℝ ↦ t ^ (-(p * s)) * phiTraceFun (t ^ p • (p⁻¹ • K)) H (p + 1) (p * s) (t • A))
      atTop (𝓝 (upsilonTraceFun K H p s A)) :=
  tendsto_mul_phiTraceFun_upsilonTraceFun_of_filter (eventually_gt_atTop 0)
    (tendsto_rpow_neg_atTop hp) hK hH hp.ne' s hA hpos

private lemma convexOn_mul_upsilonTraceFun_of_phiTraceFun (σ : ℝ) {K : Matrix n n 𝕜}
    (hK : K.PosSemidef) (H : Matrix n n 𝕜) {p s : ℝ} (hp : p ≠ 0)
    (hphi : ∀ {M H₁ : Matrix n n 𝕜}, M.PosSemidef → ‖H₁‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
        (fun A ↦ σ * phiTraceFun (p⁻¹ • M) H₁ (p + 1) (p * s) A)) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ σ * upsilonTraceFun K H p s A) := by
  rcases eq_or_ne s 0 with rfl | hs
  · refine (convexOn_const (σ * Fintype.card n) TauCeti.convex_setOfPred_posDef).congr
      fun A hA ↦ by rw [upsilonTraceFun_zero_exp_right hK p hA]
  let c : ℝ := ‖H‖ + 1
  have hc : 0 < c := by positivity
  set H₁ : Matrix n n 𝕜 := c⁻¹ • H
  set K₁ : Matrix n n 𝕜 := (c ^ 2)⁻¹ • K
  have hH₁ : ‖H₁‖ ≤ 1 := norm_inv_smul_add_one_le_one H
  have hK₁ : K₁.PosSemidef := hK.smul (inv_nonneg.mpr (sq_nonneg c))
  obtain ⟨K', d, hK', hpos, hshift⟩ := exists_posDef_shift_upsilonTraceFun hK₁ H₁ p
  obtain ⟨l, _, ht_pos, hlim⟩ : ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ t in l, 0 < t) ∧
      ∀ {A : Matrix n n 𝕜}, A.PosDef → Tendsto
        (fun t ↦ t ^ (-(p * s)) * phiTraceFun (t ^ p • (p⁻¹ • K')) H₁ (p + 1) (p * s) (t • A))
        l (𝓝 (upsilonTraceFun K' H₁ p s A)) :=
    hp.lt_or_gt.elim
      (fun hn ↦ ⟨𝓝[>] 0, inferInstance, self_mem_nhdsWithin, fun hA ↦
        tendsto_mul_phiTraceFun_upsilonTraceFun_nhdsGT_zero hK' hH₁ hn s hA (hpos hA)⟩)
      (fun hp' ↦ ⟨atTop, inferInstance, eventually_gt_atTop 0, fun hA ↦
        tendsto_mul_phiTraceFun_upsilonTraceFun_atTop hK' hH₁ hp' s hA (hpos hA)⟩)
  have hK'_conv : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ σ * upsilonTraceFun K' H₁ p s A) := by
    refine TauCeti.convexOn_of_tendsto (l := l)
      (F := fun t A ↦
        t ^ (-(p * s)) * (σ * phiTraceFun (t ^ p • (p⁻¹ • K')) H₁ (p + 1) (p * s) (t • A))) ?_
      fun A hA ↦ ((hlim hA).const_mul σ).congr fun t ↦ mul_left_comm σ _ _
    refine ht_pos.mono fun t ht ↦ ?_
    rw [smul_comm (t ^ p) p⁻¹ K']
    exact convexOn_posDef_mul_comp_smul (Real.rpow_nonneg ht.le (-(p * s))) ht
      (hphi (hK'.smul (Real.rpow_nonneg ht.le p)) hH₁)
  have hK₁_conv : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ σ * upsilonTraceFun K₁ H₁ p s A) :=
    (hK'_conv.add_const (-(σ * d))).congr fun A hA ↦ by
      change σ * upsilonTraceFun K' H₁ p s A + -(σ * d) = σ * upsilonTraceFun K₁ H₁ p s A
      rw [hshift hs hA]; ring
  refine (hK₁_conv.smul (Real.rpow_nonneg (sq_nonneg c) s)).congr fun A hA ↦ ?_
  have hsc := upsilonTraceFun_smul_sq_smul hK₁ H₁ c p s hA
  dsimp only [K₁, H₁] at hsc
  rw [smul_inv_smul₀ (pow_ne_zero 2 hc.ne') K, smul_inv_smul₀ hc.ne' H] at hsc
  change (c ^ 2) ^ s • (σ * upsilonTraceFun K₁ H₁ p s A) = σ * upsilonTraceFun K H p s A
  rw [hsc, smul_eq_mul]; ring

private lemma convexOn_upsilonTraceFun_of_phiTraceFun {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp : p ≠ 0)
    (hphi : ∀ {M H₁ : Matrix n n 𝕜}, M.PosSemidef → ‖H₁‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun (p⁻¹ • M) H₁ (p + 1) (p * s))) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  simpa only [one_mul] using convexOn_mul_upsilonTraceFun_of_phiTraceFun 1 hK H hp
    fun hM hH₁ ↦ by simpa only [one_mul] using hphi hM hH₁

private lemma concaveOn_upsilonTraceFun_of_phiTraceFun {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp : p ≠ 0)
    (hphi : ∀ {M H₁ : Matrix n n 𝕜}, M.PosSemidef → ‖H₁‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun (p⁻¹ • M) H₁ (p + 1) (p * s))) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rw [← neg_neg (upsilonTraceFun K H p s)]
  refine ConvexOn.neg ?_
  refine (convexOn_mul_upsilonTraceFun_of_phiTraceFun (-1) hK H hp fun hM hH₁ ↦ ?_).congr
    fun A _ ↦ neg_one_mul _
  exact (hphi hM hH₁).neg.congr fun A _ ↦ (neg_one_mul _).symm

/-- Concavity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$-1 \le p \le 0$, $s \le 0$, and $p s \le 1$. -/
theorem concaveOn_upsilonTraceFun_first_mul {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hs0 : s ≤ 0) (hps : p * s ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hp0.eq_or_lt with rfl | hp_neg
  · exact (concaveOn_const (RCLike.re ((K + Hᴴ * H) ^ s).trace)
      TauCeti.convex_setOfPred_posDef).congr fun A hA ↦
        (upsilonTraceFun_zero_exp_left K H s hA).symm
  · refine concaveOn_upsilonTraceFun_of_phiTraceFun hK H hp_neg.ne fun {M H₁} hM hH₁ ↦ ?_
    have hneg : (-(p⁻¹ • M)).PosSemidef := by
      rw [← neg_smul]
      exact hM.smul (neg_nonneg.mpr (inv_nonpos.mpr hp_neg.le))
    exact concaveOn_phiTraceFun_first (by linarith) (by linarith) hneg hH₁
      (mul_nonneg_of_nonpos_of_nonpos hp_neg.le hs0) hps

/-- Concavity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$-1 \le p < 0$, and $p^{-1} \le s \le 0$. -/
theorem concaveOn_upsilonTraceFun_first {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) (hsp : p⁻¹ ≤ s) (hs0 : s ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  have hps : p * s ≤ 1 := by
    calc p * s ≤ p * p⁻¹ := mul_le_mul_of_nonpos_left hsp hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne
  exact concaveOn_upsilonTraceFun_first_mul hK H hp1 hp0.le hs0 hps

/-- Concavity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$0 \le p \le 1$, $0 \le s$, and $p s \le 1$. -/
theorem concaveOn_upsilonTraceFun_second_mul {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hps : p * s ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · exact (concaveOn_const (RCLike.re ((K + Hᴴ * H) ^ s).trace)
      TauCeti.convex_setOfPred_posDef).congr fun A hA ↦
        (upsilonTraceFun_zero_exp_left K H s hA).symm
  · refine concaveOn_upsilonTraceFun_of_phiTraceFun hK H hp_pos.ne' fun {M H₁} hM hH₁ ↦ ?_
    exact concaveOn_phiTraceFun_second (by linarith) (by linarith)
      (hM.smul (inv_nonneg.mpr hp_pos.le)) hH₁ (mul_nonneg hp_pos.le hs0) hps

/-- Concavity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$0 < p \le 1$, and $0 \le s \le p^{-1}$. -/
theorem concaveOn_upsilonTraceFun_second {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hsp : s ≤ p⁻¹) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  have hps : p * s ≤ 1 := by
    calc p * s ≤ p * p⁻¹ := mul_le_mul_of_nonneg_left hsp hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne'
  exact concaveOn_upsilonTraceFun_second_mul hK H hp0.le hp1 hs0 hps

/-- Convexity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$-1 \le p \le 0$, and $0 \le s$. -/
theorem convexOn_upsilonTraceFun_first {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hs0 : 0 ≤ s) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hp0.eq_or_lt with rfl | hp_neg
  · exact (convexOn_const (RCLike.re ((K + Hᴴ * H) ^ s).trace)
      TauCeti.convex_setOfPred_posDef).congr fun A hA ↦
        (upsilonTraceFun_zero_exp_left K H s hA).symm
  · refine convexOn_upsilonTraceFun_of_phiTraceFun hK H hp_neg.ne fun {M H₁} hM hH₁ ↦ ?_
    have hneg : (-(p⁻¹ • M)).PosSemidef := by
      rw [← neg_smul]
      exact hM.smul (neg_nonneg.mpr (inv_nonpos.mpr hp_neg.le))
    exact convexOn_phiTraceFun_third (by linarith) (by linarith) hneg hH₁
      (mul_nonpos_of_nonpos_of_nonneg hp_neg.le hs0)

/-- Convexity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$0 \le p \le 1$, and $s \le 0$. -/
theorem convexOn_upsilonTraceFun_second {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : s ≤ 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · exact (convexOn_const (RCLike.re ((K + Hᴴ * H) ^ s).trace)
      TauCeti.convex_setOfPred_posDef).congr fun A hA ↦
        (upsilonTraceFun_zero_exp_left K H s hA).symm
  · refine convexOn_upsilonTraceFun_of_phiTraceFun hK H hp_pos.ne' fun {M H₁} hM hH₁ ↦ ?_
    exact convexOn_phiTraceFun_fourth (by linarith) (by linarith)
      (hM.smul (inv_nonneg.mpr hp_pos.le)) hH₁ (mul_nonpos_of_nonneg_of_nonpos hp_pos.le hs0)

/-- Convexity of $\Upsilon^K_{p,s}$ on the positive definite cone when $K \ge 0$,
$1 \le p \le 2$, and $p^{-1} \le s$. -/
theorem convexOn_upsilonTraceFun_third {K : Matrix n n 𝕜} (hK : K.PosSemidef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hsp : p⁻¹ ≤ s) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  have hp_pos : 0 < p := by linarith
  have hps : 1 ≤ p * s := by
    calc (1 : ℝ) = p * p⁻¹ := (mul_inv_cancel₀ hp_pos.ne').symm
      _ ≤ p * s := mul_le_mul_of_nonneg_left hsp hp_pos.le
  refine convexOn_upsilonTraceFun_of_phiTraceFun hK H hp_pos.ne' fun {M H₁} hM hH₁ ↦ ?_
  exact convexOn_phiTraceFun_fifth (by linarith) (by linarith)
    (hM.smul (inv_nonneg.mpr hp_pos.le)) hH₁ hps

/-- Combined concavity corollary for $\Upsilon^K_{p,s}$ on the positive definite cone: for
$K \ge 0$ and any $H$, $\Upsilon^K_{p,s}$ is concave whenever ($-1 \le p \le 0$, $s \le 0$, and
$p s \le 1$) or ($0 \le p \le 1$, $0 \le s$, and $p s \le 1$). -/
theorem concaveOn_upsilonTraceFun_main {K : Matrix n n 𝕜} (hK : K.PosSemidef) (H : Matrix n n 𝕜)
    {p s : ℝ}
    (hregime :
      (-1 ≤ p ∧ p ≤ 0 ∧ s ≤ 0 ∧ p * s ≤ 1) ∨ (0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ s ∧ p * s ≤ 1)) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hregime with ⟨hp1, hp0, hs0, hps⟩ | ⟨hp0, hp1, hs0, hps⟩
  · exact concaveOn_upsilonTraceFun_first_mul hK H hp1 hp0 hs0 hps
  · exact concaveOn_upsilonTraceFun_second_mul hK H hp0 hp1 hs0 hps

/-- Combined convexity corollary for $\Upsilon^K_{p,s}$ on the positive definite cone: for any
positive semidefinite $K$ and arbitrary matrix $H$, $\Upsilon^K_{p,s}$ is convex whenever
($-1 \le p \le 0$ and $0 \le s$), ($0 \le p \le 1$ and $s \le 0$), or ($1 \le p \le 2$ and
$p^{-1} \le s$). -/
theorem convexOn_upsilonTraceFun_main {K : Matrix n n 𝕜} (hK : K.PosSemidef) (H : Matrix n n 𝕜)
    {p s : ℝ}
    (hregime :
      (-1 ≤ p ∧ p ≤ 0 ∧ 0 ≤ s) ∨ (0 ≤ p ∧ p ≤ 1 ∧ s ≤ 0) ∨ (1 ≤ p ∧ p ≤ 2 ∧ p⁻¹ ≤ s)) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun K H p s) := by
  rcases hregime with ⟨hp1, hp0, hs0⟩ | ⟨hp0, hp1, hs0⟩ | ⟨hp1, hp2, hsp⟩
  · exact convexOn_upsilonTraceFun_first hK H hp1 hp0 hs0
  · exact convexOn_upsilonTraceFun_second hK H hp0 hp1 hs0
  · exact convexOn_upsilonTraceFun_third hK H hp1 hp2 hsp

end UpsilonCorollary

/-! ### Inversion duality at $K = 0$ and non-commuting $2 \times 2$ witnesses -/

section DualityAndWitnesses

section Duality

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_inv_conjTranspose {H : Matrix n n 𝕜} (hHu : IsUnit H) : IsUnit (Hᴴ)⁻¹ := by
  rw [isUnit_iff_isUnit_det, det_nonsing_inv, det_conjTranspose]
  exact (isUnit_det_of_isUnit hHu).star.ringInverse

private lemma inv_conjTranspose_inv_conjTranspose {H : Matrix n n 𝕜} (hHu : IsUnit H) :
    (((Hᴴ)⁻¹)ᴴ)⁻¹ = H := by
  have hHct_det : IsUnit Hᴴ.det := by
    rw [det_conjTranspose]
    exact (isUnit_det_of_isUnit hHu).star
  rw [← conjTranspose_nonsing_inv (Hᴴ)⁻¹,
    Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv Hᴴ hHct_det), conjTranspose_conjTranspose]

/-- Inversion duality of $\Upsilon^0_{p,s}$ for invertible $H$: for any unit $H$, exponents
$p, s \in \mathbb{R}$, and positive definite $A$,
$\Upsilon^0_{-p,-s}(A) = \Upsilon^0_{(H^*)^{-1}, p, s}(A)$. -/
theorem upsilonTraceFun_zero_neg_neg {H A : Matrix n n 𝕜} (hHu : IsUnit H) (p s : ℝ)
    (hA : A.PosDef) :
    upsilonTraceFun 0 H (-p) (-s) A = upsilonTraceFun 0 (Hᴴ)⁻¹ p s A := by
  set M : Matrix n n 𝕜 := Hᴴ * A ^ (-p) * H
  have hM : M.PosDef :=
    (hA.rpow_posDef (-p)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hHu)
  have hHdet : IsUnit H.det := isUnit_det_of_isUnit hHu
  have hHct_det : IsUnit Hᴴ.det := by rw [det_conjTranspose]; exact hHdet.star
  have hAp : A ^ (-p) * A ^ p = 1 := by
    rw [← CFC.rpow_add hA.isUnit, neg_add_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have hprod : M * (((Hᴴ)⁻¹)ᴴ * A ^ p * (Hᴴ)⁻¹) = 1 := by
    dsimp only [M]
    rw [← conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
    calc
      (Hᴴ * A ^ (-p) * H) * (H⁻¹ * A ^ p * (H⁻¹)ᴴ)
          = Hᴴ * A ^ (-p) * (H * H⁻¹) * A ^ p * (H⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Hᴴ * (A ^ (-p) * A ^ p) * (H⁻¹)ᴴ := by
          rw [Matrix.mul_nonsing_inv _ hHdet, Matrix.mul_one, Matrix.mul_assoc Hᴴ]
      _ = Hᴴ * (Hᴴ)⁻¹ := by rw [hAp, Matrix.mul_one, conjTranspose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv _ hHct_det
  rw [upsilonTraceFun_zero_left, upsilonTraceFun_zero_left, show Hᴴ * A ^ (-p) * H = M from rfl,
    hM.rpow_neg s, Matrix.inv_eq_right_inv hprod]

/-- Counterpart equivalence of concavity at $K = 0$ under $(p, s) \leftrightarrow (-p, -s)$ across
all invertible matrices $H$. -/
theorem forall_isUnit_concaveOn_upsilonTraceFun_zero_neg_iff (p s : ℝ) :
    (∀ H : Matrix n n 𝕜, IsUnit H →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun 0 H (-p) (-s))) ↔
    (∀ H : Matrix n n 𝕜, IsUnit H →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun 0 H p s)) := by
  refine ⟨fun h H hHu ↦ ?_, fun h H hHu ↦ ?_⟩
  · refine (h (Hᴴ)⁻¹ (isUnit_inv_conjTranspose hHu)).congr fun A hA ↦ ?_
    rw [upsilonTraceFun_zero_neg_neg (isUnit_inv_conjTranspose hHu) p s hA,
      inv_conjTranspose_inv_conjTranspose hHu]
  · exact (h (Hᴴ)⁻¹ (isUnit_inv_conjTranspose hHu)).congr fun A hA ↦
      (upsilonTraceFun_zero_neg_neg hHu p s hA).symm

/-- Counterpart equivalence of convexity at $K = 0$ under $(p, s) \leftrightarrow (-p, -s)$ across
all invertible matrices $H$. -/
theorem forall_isUnit_convexOn_upsilonTraceFun_zero_neg_iff (p s : ℝ) :
    (∀ H : Matrix n n 𝕜, IsUnit H →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun 0 H (-p) (-s))) ↔
    (∀ H : Matrix n n 𝕜, IsUnit H →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (upsilonTraceFun 0 H p s)) := by
  refine ⟨fun h H hHu ↦ ?_, fun h H hHu ↦ ?_⟩
  · refine (h (Hᴴ)⁻¹ (isUnit_inv_conjTranspose hHu)).congr fun A hA ↦ ?_
    rw [upsilonTraceFun_zero_neg_neg (isUnit_inv_conjTranspose hHu) p s hA,
      inv_conjTranspose_inv_conjTranspose hHu]
  · exact (h (Hᴴ)⁻¹ (isUnit_inv_conjTranspose hHu)).congr fun A hA ↦
      (upsilonTraceFun_zero_neg_neg hHu p s hA).symm

end Duality

section Witnesses

private def witnessA₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
private def witnessA₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private noncomputable def witnessHContr : Matrix (Fin 2) (Fin 2) ℝ := !![0, (1 / 2 : ℝ); 1 / 2, 0]
private def witnessHBig : Matrix (Fin 2) (Fin 2) ℝ := !![0, (2 : ℝ); 1, 0]
private def witnessLPos : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

private lemma posDef_of_fin_two {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h; apply hx; ext i; fin_cases i <;> simp [h]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one]
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · have h0 : x 0 ≠ 0 := hx01.resolve_right (not_not.mpr h1)
      rw [h1]; nlinarith [mul_pos ha (sq_pos_of_ne_zero h0)]
    · have hid : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) =
          (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * (x 1) ^ 2 := by ring
      have hpos : 0 < a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) := by
        nlinarith [hid, sq_nonneg (a * x 0 + b * x 1),
          mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero h1)]
      exact pos_of_mul_pos_right hpos ha.le

private lemma posDef_witnessA₁ : witnessA₁.PosDef := posDef_of_fin_two (by norm_num) (by norm_num)
private lemma posDef_witnessA₂ : witnessA₂.PosDef := posDef_of_fin_two (by norm_num) (by norm_num)
private lemma posSemidef_witnessLPos : witnessLPos.PosSemidef :=
  (posDef_of_fin_two (by norm_num) (by norm_num)).posSemidef

private lemma witnessA₁_mul_witnessA₂_ne : witnessA₁ * witnessA₂ ≠ witnessA₂ * witnessA₁ := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [witnessA₁, witnessA₂, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma norm_witnessHContr_le_one : ‖witnessHContr‖ ≤ 1 := by
  rw [← posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one]
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) - witnessHContrᴴ * witnessHContr =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [witnessHContr, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [heq]
  exact PosDef.one.posSemidef.smul (by norm_num)

private lemma one_lt_norm_witnessHBig : 1 < ‖witnessHBig‖ := by
  by_contra! hle
  have hpsd :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one witnessHBig).mpr hle
  have hq := hpsd.dotProduct_mulVec_nonneg ![0, 1]
  norm_num [witnessHBig, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply] at hq

/-- Non-commuting $2 \times 2$ positive definite witness for all five concavity and convexity
regimes of $\varphi^L_{p,q}$. -/
theorem main_theorem_nonvacuous_witness_fin_two :
    ∃ (A₁ A₂ H Lpos Lneg : Matrix (Fin 2) (Fin 2) ℝ),
      let M := (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂
      A₁.PosDef ∧ A₂.PosDef ∧ A₁ * A₂ ≠ A₂ * A₁ ∧ ‖H‖ ≤ 1 ∧ H * A₁ ≠ A₁ * H ∧
      Lpos ≠ 0 ∧ Lpos.PosSemidef ∧ Lneg ≠ 0 ∧ (-Lneg).PosSemidef ∧
      ((1 / 2 : ℝ) * phiTraceFun Lneg H (1 / 2) (1 / 2) A₁ +
        (1 / 2 : ℝ) * phiTraceFun Lneg H (1 / 2) (1 / 2) A₂ ≤
          phiTraceFun Lneg H (1 / 2) (1 / 2) M) ∧
      ((1 / 2 : ℝ) * phiTraceFun Lpos H (3 / 2) (1 / 2) A₁ +
        (1 / 2 : ℝ) * phiTraceFun Lpos H (3 / 2) (1 / 2) A₂ ≤
          phiTraceFun Lpos H (3 / 2) (1 / 2) M) ∧
      (phiTraceFun Lneg H (1 / 2) (-1 / 2) M ≤
        (1 / 2 : ℝ) * phiTraceFun Lneg H (1 / 2) (-1 / 2) A₁ +
          (1 / 2 : ℝ) * phiTraceFun Lneg H (1 / 2) (-1 / 2) A₂) ∧
      (phiTraceFun Lpos H (3 / 2) (-1 / 2) M ≤
        (1 / 2 : ℝ) * phiTraceFun Lpos H (3 / 2) (-1 / 2) A₁ +
          (1 / 2 : ℝ) * phiTraceFun Lpos H (3 / 2) (-1 / 2) A₂) ∧
      (phiTraceFun Lpos H (5 / 2) (3 / 2) M ≤
        (1 / 2 : ℝ) * phiTraceFun Lpos H (5 / 2) (3 / 2) A₁ +
          (1 / 2 : ℝ) * phiTraceFun Lpos H (5 / 2) (3 / 2) A₂) := by
  have hneg : (- -witnessLPos).PosSemidef := by simpa using posSemidef_witnessLPos
  refine ⟨witnessA₁, witnessA₂, witnessHContr, witnessLPos, -witnessLPos, posDef_witnessA₁,
    posDef_witnessA₂, witnessA₁_mul_witnessA₂_ne, norm_witnessHContr_le_one, ?_, ?_,
    posSemidef_witnessLPos, ?_, hneg, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    norm_num [witnessHContr, witnessA₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num [witnessLPos] at h00
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num [witnessLPos] at h00
  · simpa only [smul_eq_mul] using (concaveOn_phiTraceFun_first (by norm_num) (by norm_num)
      hneg norm_witnessHContr_le_one (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (concaveOn_phiTraceFun_second (by norm_num) (by norm_num)
      posSemidef_witnessLPos norm_witnessHContr_le_one (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_phiTraceFun_third (by norm_num) (by norm_num)
      hneg norm_witnessHContr_le_one (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_phiTraceFun_fourth (by norm_num) (by norm_num)
      posSemidef_witnessLPos norm_witnessHContr_le_one (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_phiTraceFun_fifth (by norm_num) (by norm_num)
      posSemidef_witnessLPos norm_witnessHContr_le_one (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)

/-- Non-commuting $2 \times 2$ positive definite witness (with $\|H\| > 1$) for all five concavity
and convexity regimes of $\Upsilon^K_{p,s}$. -/
theorem upsilon_corollary_nonvacuous_witness_fin_two :
    ∃ (A₁ A₂ K H : Matrix (Fin 2) (Fin 2) ℝ),
      let M := (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂
      A₁.PosDef ∧ A₂.PosDef ∧ A₁ * A₂ ≠ A₂ * A₁ ∧ K ≠ 0 ∧ K.PosSemidef ∧ 1 < ‖H‖ ∧
      H * A₁ ≠ A₁ * H ∧
      ((1 / 2 : ℝ) * upsilonTraceFun K H (-1 / 2) (-1) A₁ +
        (1 / 2 : ℝ) * upsilonTraceFun K H (-1 / 2) (-1) A₂ ≤
          upsilonTraceFun K H (-1 / 2) (-1) M) ∧
      ((1 / 2 : ℝ) * upsilonTraceFun K H (1 / 2) 1 A₁ +
        (1 / 2 : ℝ) * upsilonTraceFun K H (1 / 2) 1 A₂ ≤ upsilonTraceFun K H (1 / 2) 1 M) ∧
      (upsilonTraceFun K H (-1 / 2) 1 M ≤ (1 / 2 : ℝ) * upsilonTraceFun K H (-1 / 2) 1 A₁ +
        (1 / 2 : ℝ) * upsilonTraceFun K H (-1 / 2) 1 A₂) ∧
      (upsilonTraceFun K H (1 / 2) (-1) M ≤ (1 / 2 : ℝ) * upsilonTraceFun K H (1 / 2) (-1) A₁ +
        (1 / 2 : ℝ) * upsilonTraceFun K H (1 / 2) (-1) A₂) ∧
      (upsilonTraceFun K H (3 / 2) 1 M ≤ (1 / 2 : ℝ) * upsilonTraceFun K H (3 / 2) 1 A₁ +
        (1 / 2 : ℝ) * upsilonTraceFun K H (3 / 2) 1 A₂) := by
  refine ⟨witnessA₁, witnessA₂, witnessLPos, witnessHBig, posDef_witnessA₁, posDef_witnessA₂,
    witnessA₁_mul_witnessA₂_ne, ?_, posSemidef_witnessLPos, one_lt_norm_witnessHBig,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num [witnessLPos] at h00
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    norm_num [witnessHBig, witnessA₁, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · simpa only [smul_eq_mul] using (concaveOn_upsilonTraceFun_first posSemidef_witnessLPos
      witnessHBig (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (concaveOn_upsilonTraceFun_second posSemidef_witnessLPos
      witnessHBig (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_upsilonTraceFun_first posSemidef_witnessLPos
      witnessHBig (by norm_num) (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_upsilonTraceFun_second posSemidef_witnessLPos
      witnessHBig (by norm_num) (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)
  · simpa only [smul_eq_mul] using (convexOn_upsilonTraceFun_third posSemidef_witnessLPos
      witnessHBig (by norm_num) (by norm_num) (by norm_num)).2
      posDef_witnessA₁ posDef_witnessA₂ (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end DualityAndWitnesses

end Papers.arxiv_2307_13097
