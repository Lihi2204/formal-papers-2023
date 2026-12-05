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

public import Papers.arxiv_2307_13097.MainTraceFunction

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Section 3 (Part 2): Scaling, Corollary 3.1, Symmetry Lemma, and Operator Concavity

Formalization of the scaling identities for $\varphi^L_{p,q}$, the connection with the
homogeneous power-trace functional (Corollary 3.1) together with counterexamples to its literal
$A^p$ typo, the reflection symmetry $(p, L) \mapsto (2 - p, -L)$ (Lemma 3.2), and the operator
concavity of $A \mapsto (K + H^* A^p H)^s$ for $-1 \le p, s \le 0$ (Proposition 3.3) in Section 3
(`lines 350–466` and `578–580`) of Frank Hansen, *Geometric properties for a class of deformed
trace functions* (`arXiv:2307.13097v1`, `main.tex`), proved under
standard Lean axioms over an `RCLike` field `𝕜`.

## Main declarations

- **Scaling identities**:
  - `mul_phiTraceFun_smul`, `mul_phiTraceFun_smul_left_smul`.
- **Connection with homogeneous power-trace functions and literal-$A^p$ counterexamples**:
  - `convexOn_psiTraceFun_zero_of_phiTraceFun`, `concaveOn_psiTraceFun_zero_of_phiTraceFun`,
    `forall_convexOn_phiTraceFun_iff_psiTraceFun_zero`,
    `forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero`,
    `concaveOn_phiTraceFun_two_one`, `not_concaveOn_psiTraceFun_two_one_fin_two`,
    `convexOn_phiTraceFun_half_neg_half`, `not_convexOn_psiTraceFun_half_neg_half_fin_two`.
- **Reflection symmetry $(p, L) \mapsto (2 - p, -L)$**:
  - `psiTraceFun_zero_one_sub_eq_inv_conjTranspose`,
    `convexOn_psiTraceFun_zero_one_sub_of_phiTraceFun`,
    `concaveOn_psiTraceFun_zero_one_sub_of_phiTraceFun`,
    `convexOn_phiTraceFun_two_sub_of_sum`, `concaveOn_phiTraceFun_two_sub_of_sum`,
    `forall_convexOn_phiTraceFun_two_sub`, `forall_concaveOn_phiTraceFun_two_sub`.
- **Operator concavity of $(K + H^* A^p H)^s$ and trace consequences**:
  - `concaveOn_rpow_add_conjTranspose_rpow_mul`,
    `concaveOn_rpow_add_conjTranspose_rpow_mul_of_posSemidef`,
    `concaveOn_psiTraceFun_of_neg`,
    `concaveOn_rpow_matrixDeformedExp_of_le_one_sub`,
    `concaveOn_phiTraceFun_of_le_one_sub`.

## Source correspondence

- Section 3 (`lines 405–407`) and Section 4.1 (`lines 578–580`), Eq. (8):
  `mul_phiTraceFun_smul`, `mul_phiTraceFun_smul_left_smul`.
- Section 3 (`lines 351–354`), Corollary 3.1:
  `forall_convexOn_phiTraceFun_iff_psiTraceFun_zero`,
  `forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero`.
- Section 3 (`lines 398–423`), Lemma 3.2:
  `convexOn_phiTraceFun_two_sub_of_sum`, `concaveOn_phiTraceFun_two_sub_of_sum`,
  `forall_convexOn_phiTraceFun_two_sub`, `forall_concaveOn_phiTraceFun_two_sub`.
- Section 3.1 (`lines 445–465`) and Section 4 (`lines 503–504`), Proposition 3.3:
  `concaveOn_rpow_add_conjTranspose_rpow_mul`,
  `concaveOn_rpow_add_conjTranspose_rpow_mul_of_posSemidef`,
  `concaveOn_psiTraceFun_of_neg`, `concaveOn_rpow_matrixDeformedExp_of_le_one_sub`,
  `concaveOn_phiTraceFun_of_le_one_sub`.

## Formalization Notes

- In Corollary 3.1 (`lines 351–354` of `main.tex`, `arXiv:2307.13097v1`), the exponent in
  $A \mapsto \mathrm{tr}(H^* A^p H)^{q/(p-1)}$ is a typographical slip for $A^{p-1}$ (as shown in
  Eq. (3) on `line 345` and `line 410`). `not_concaveOn_psiTraceFun_two_one_fin_two` (at $p = 2$,
  $q = 1$) and `not_convexOn_psiTraceFun_half_neg_half_fin_two` (at $p = 1/2$, $q = -1/2$) exhibit
  $2 \times 2$ real positive definite counterexamples to the literal $A^p$ expression, while
  `forall_convexOn_phiTraceFun_iff_psiTraceFun_zero` and
  `forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero` prove the repaired equivalence with
  $A^{p-1}$.
- On `line 422` of `main.tex`, the proof of Lemma 3.2 cites `\ref{lemma: the symmetry}` (itself)
  where Lemma 2.2 (`\ref{the psi-function}`) is intended.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter Matrix MeasureTheory NormedSpace Polynomial Real Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder NNReal

/-! ### Private analytical and order helpers -/

section Helpers

section FiniteOnly

variable {n 𝕜 : Type*} [RCLike 𝕜] [Finite n]

private lemma posSemidef_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Matrix n n 𝕜} {M : Matrix n n 𝕜} (hF : ∀ᶠ i in l, (F i).PosSemidef)
    (hlim : Tendsto F l (𝓝 M)) : M.PosSemidef := by
  classical
  let : Fintype n := Fintype.ofFinite n
  have hherm : M.IsHermitian :=
    Matrix.isClosed_setOfPred_isHermitian.mem_of_tendsto hlim (hF.mono fun _ hi ↦ hi.isHermitian)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  have hqlim : Tendsto (fun i ↦ star v ⬝ᵥ F i *ᵥ v) l (𝓝 (star v ⬝ᵥ M *ᵥ v)) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto M).comp
      hlim
  have hre : 0 ≤ RCLike.re (star v ⬝ᵥ M *ᵥ v) :=
    ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp hqlim)
      (hF.mono fun _ hi ↦ (RCLike.nonneg_iff.mp (hi.dotProduct_mulVec_nonneg v)).1)
  have him : RCLike.im (star v ⬝ᵥ M *ᵥ v) = 0 :=
    tendsto_nhds_unique (RCLike.continuous_im.continuousAt.tendsto.comp hqlim)
      (tendsto_const_nhds.congr'
        (hF.mono fun _ hi ↦ (RCLike.nonneg_iff.mp (hi.dotProduct_mulVec_nonneg v)).2.symm))
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

private lemma matrix_concaveOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Matrix n n 𝕜 → Matrix n n 𝕜} {f : Matrix n n 𝕜 → Matrix n n 𝕜}
    {s : Set (Matrix n n 𝕜)} (hs : Convex ℝ s)
    (hF : ∀ᶠ i in l, ConcaveOn ℝ s (F i))
    (hf : ∀ A ∈ s, Tendsto (fun i ↦ F i A) l (𝓝 (f A))) :
    ConcaveOn ℝ s f := by
  refine ⟨hs, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • A₁ + b • A₂ ∈ s := hs hA₁ hA₂ ha hb hab
  rw [Matrix.le_iff]
  refine posSemidef_of_tendsto (l := l)
    (F := fun i ↦ F i (a • A₁ + b • A₂) - (a • F i A₁ + b • F i A₂)) ?_ ?_
  · refine hF.mono fun i hi ↦ ?_
    rw [← Matrix.le_iff]
    exact hi.2 hA₁ hA₂ ha hb hab
  · exact (hf _ hcomb).sub (((hf A₁ hA₁).const_smul a).add ((hf A₂ hA₂).const_smul b))

end FiniteOnly

section NoDecidableEq

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

private lemma conjTranspose_mul_mul_mono (H : Matrix n n 𝕜) {X Y : Matrix n n 𝕜} (hXY : X ≤ Y) :
    Hᴴ * X * H ≤ Hᴴ * Y * H := by
  rw [Matrix.le_iff] at hXY ⊢
  rw [show Hᴴ * Y * H - Hᴴ * X * H = Hᴴ * (Y - X) * H by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact hXY.conjTranspose_mul_mul_same H

private lemma continuous_re_trace : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re M.trace) :=
  RCLike.continuous_re.comp continuous_id.matrix_trace

private lemma re_trace_mono {X Y : Matrix n n 𝕜} (hXY : X ≤ Y) :
    RCLike.re X.trace ≤ RCLike.re Y.trace := by
  classical
  rw [Matrix.le_iff] at hXY
  have h : 0 ≤ RCLike.re (Y - X).trace := by
    rw [hXY.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hXY.eigenvalues_nonneg i
  rw [trace_sub, map_sub, sub_nonneg] at h
  exact h

end NoDecidableEq

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_det_of_isUnit {M : Matrix n n 𝕜} (hM : IsUnit M) : IsUnit M.det :=
  (isUnit_iff_isUnit_det M).mp hM

private lemma mulVec_injective_of_isUnit {M : Matrix n n 𝕜} (hM : IsUnit M) :
    Function.Injective M.mulVec := by
  intro x y hxy
  have h := congrArg M⁻¹.mulVec hxy
  simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hM)] using h

private lemma norm_inv_smul_add_one_le_one (H : Matrix n n 𝕜) :
    ‖(‖H‖ + 1)⁻¹ • H‖ ≤ 1 := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hc : 0 < ‖H‖ + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  exact (inv_mul_le_iff₀ hc).mpr (by linarith)

private lemma isUnit_smul_of_pos {c : ℝ} (hc : 0 < c) {K : Matrix n n 𝕜} (hK : IsUnit K) :
    IsUnit (c • K) := by
  rw [isUnit_iff_isUnit_det, Matrix.det_smul_of_tower, Algebra.smul_def, map_pow]
  have hc_ne : (algebraMap ℝ 𝕜 c) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc.ne'
  exact ((pow_ne_zero _ hc_ne).isUnit).mul (isUnit_det_of_isUnit hK)

private lemma posSemidef_smul_rpow {M : Matrix n n 𝕜} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (s : ℝ) : (c • M) ^ s = c ^ s • M ^ s := by
  have hcM : (c • M).PosSemidef := hM.smul hc
  rw [CFC.rpow_eq_cfc_real hcM.nonneg, CFC.rpow_eq_cfc_real hM.nonneg,
    ← cfc_comp_const_mul c (fun x : ℝ ↦ x ^ s) M
      ((M.finite_real_spectrum.image _).continuousOn _) hM.isHermitian.isSelfAdjoint,
    ← cfc_const_mul (c ^ s) (fun x : ℝ ↦ x ^ s) M (M.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun x hx ↦ Real.mul_rpow hc (spectrum_nonneg_of_nonneg hM.nonneg hx)

private lemma psiTraceFun_zero_smul_left (H : Matrix n n 𝕜) {c : ℝ} (hc : 0 ≤ c) (p s : ℝ)
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    psiTraceFun 0 (c • H) p s A = c ^ (2 * s) * psiTraceFun 0 H p s A := by
  have hP : (Hᴴ * A ^ p * H).PosSemidef :=
    (hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H
  have hconj : (c • H)ᴴ * A ^ p * (c • H) = (c ^ (2 : ℝ)) • (Hᴴ * A ^ p * H) := by
    rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, Real.rpow_two, sq]
  rw [psiTraceFun_zero_left, psiTraceFun_zero_left, hconj,
    posSemidef_smul_rpow hP (Real.rpow_nonneg hc 2) s, ← Real.rpow_mul hc, trace_smul,
    RCLike.smul_re]

private lemma exists_filter_tendsto_rpow_one_sub_zero {p : ℝ} (hp : p ≠ 1) :
    ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ t in l, 0 < t) ∧
      Tendsto (fun t : ℝ ↦ t ^ (1 - p)) l (𝓝 0) := by
  rcases hp.lt_or_gt with hp1 | hp1
  · refine ⟨𝓝[>] 0, inferInstance, self_mem_nhdsWithin, ?_⟩
    have hpos : 0 < 1 - p := sub_pos.mpr hp1
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 - p)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hpos.ne'] using
        (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr hpos.le)).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · refine ⟨atTop, inferInstance, eventually_gt_atTop 0, ?_⟩
    rw [show 1 - p = -(p - 1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hp1)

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
  have hcfc_lim : Tendsto (fun i ↦ cfc g (F i)) l (𝓝 (cfc g M)) :=
    ((TauCeti.continuousOn_matrix_cfc hg).continuousWithinAt hM.isHermitian).tendsto.comp hwithin
  rw [hcfc_eq hM]
  exact hcfc_lim.congr' (hF.mono fun _ hi ↦ (hcfc_eq hi).symm)

private lemma tendsto_inv_of_posDef {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {P : Matrix n n 𝕜} (hP : P.PosDef) (hlim : Tendsto F l (𝓝 P)) :
    Tendsto (fun i ↦ (F i)⁻¹) l (𝓝 P⁻¹) := by
  have hcinv : ContinuousAt Ring.inverse P.det := by
    rw [Ring.inverse_eq_inv']
    exact NormedField.continuousAt_inv.mpr (isUnit_det_of_isUnit hP.isUnit).ne_zero
  exact (continuousAt_matrix_inv P hcinv).tendsto.comp hlim

private lemma tendsto_rpow_of_posDef {ι : Type*} {l : Filter ι} {F : ι → Matrix n n 𝕜}
    {P : Matrix n n 𝕜} (s : ℝ) (hF : ∀ᶠ i in l, (F i).PosDef) (hP : P.PosDef)
    (hlim : Tendsto F l (𝓝 P)) :
    Tendsto (fun i ↦ (F i) ^ s) l (𝓝 (P ^ s)) := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hpow_lim := tendsto_rpow_of_pos (neg_pos.mpr hs)
      (hF.mono fun _ hi ↦ hi.inv.posSemidef) hP.inv.posSemidef (tendsto_inv_of_posDef hP hlim)
    have heqP : P ^ s = (P⁻¹) ^ (-s) := by
      conv_lhs => rw [← neg_neg s]
      exact hP.rpow_neg (-s)
    rw [heqP]
    refine hpow_lim.congr' (hF.mono fun i hi ↦ ?_)
    dsimp only
    conv_rhs => rw [← neg_neg s]
    exact (hi.rpow_neg (-s)).symm
  · rw [CFC.rpow_zero P hP.posSemidef.nonneg]
    exact tendsto_const_nhds.congr'
      (hF.mono fun _ hi ↦ (CFC.rpow_zero _ hi.posSemidef.nonneg).symm)
  · exact tendsto_rpow_of_pos hs (hF.mono fun _ hi ↦ hi.posSemidef) hP.posSemidef hlim

private lemma concaveOn_real_of_tendsto {ι α : Type*} [AddCommMonoid α] [SMul ℝ α]
    {l : Filter ι} [l.NeBot] {F : ι → α → ℝ} {f : α → ℝ} {s : Set α}
    (hF : ∀ᶠ i in l, ConcaveOn ℝ s (F i))
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    ConcaveOn ℝ s f := by
  rw [← neg_convexOn_iff]
  exact TauCeti.convexOn_of_tendsto (hF.mono fun _ hi ↦ neg_convexOn_iff.mpr hi)
    fun x hx ↦ (hf x hx).neg

private lemma eventually_isUnit_add_smul_one (H : Matrix n n 𝕜) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsUnit (H + ε • (1 : Matrix n n 𝕜)) := by
  set P : 𝕜[X] := (-H).charpoly
  have hPne : P ≠ 0 := (Matrix.charpoly_monic (-H)).ne_zero
  set S : Set ℝ := (algebraMap ℝ 𝕜) ⁻¹' (↑P.roots.toFinset : Set 𝕜)
  have hSfin : S.Finite :=
    P.roots.toFinset.finite_toSet.preimage RCLike.ofReal_injective.injOn
  have hcompl : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := (hSfin.sdiff.isClosed).compl_mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hcompl, self_mem_nhdsWithin] with ε hε hεpos
  have heval_ne : P.eval (algebraMap ℝ 𝕜 ε) ≠ 0 := fun heval ↦
    hε ⟨by simpa [S, P.mem_roots hPne] using heval, hεpos.ne'⟩
  have hdet_eq : (H + ε • (1 : Matrix n n 𝕜)).det = P.eval (algebraMap ℝ 𝕜 ε) := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, Algebra.algebraMap_eq_smul_one,
      add_comm]
  rw [isUnit_iff_isUnit_det, hdet_eq]
  exact heval_ne.isUnit

private lemma convexOn_smul_phiTraceFun {L H : Matrix n n 𝕜} {p q t : ℝ} (ht : 0 < t)
    (hf : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q)) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ t ^ (-q) * phiTraceFun L H p q (t • A)) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : t • (a • A₁ + b • A₂) = a • (t • A₁) + b • (t • A₂) := by
    rw [smul_add, smul_comm t a, smul_comm t b]
  have hineq := hf.2 (hA₁.smul ht) (hA₂.smul ht) ha hb hab
  rw [← hcomb] at hineq
  simpa only [smul_eq_mul, mul_add, mul_left_comm (t ^ (-q))] using
    mul_le_mul_of_nonneg_left hineq (Real.rpow_nonneg ht.le (-q))

private lemma concaveOn_smul_phiTraceFun {L H : Matrix n n 𝕜} {p q t : ℝ} (ht : 0 < t)
    (hf : ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q)) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ t ^ (-q) * phiTraceFun L H p q (t • A)) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : t • (a • A₁ + b • A₂) = a • (t • A₁) + b • (t • A₂) := by
    rw [smul_add, smul_comm t a, smul_comm t b]
  have hineq := hf.2 (hA₁.smul ht) (hA₂.smul ht) ha hb hab
  rw [← hcomb] at hineq
  simpa only [smul_eq_mul, mul_add, mul_left_comm (t ^ (-q))] using
    mul_le_mul_of_nonneg_left hineq (Real.rpow_nonneg ht.le (-q))

private lemma cfc_inv_of_spectrum_ne_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {g : ℝ → ℝ} (hg : ∀ r ∈ spectrum ℝ A, g r ≠ 0) :
    (cfc g A)⁻¹ = cfc (fun r ↦ (g r)⁻¹) A := by
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  apply Matrix.inv_eq_right_inv
  rw [← cfc_mul g (fun r ↦ (g r)⁻¹) A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦ mul_inv_cancel₀ (hg r hr),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma cfcₙ_rpowIntegrand₀₁_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {q t : ℝ} (hq : q ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (rpowIntegrand₀₁ q t) A =
      t ^ (q - 1) • (1 : Matrix n n 𝕜) - t ^ q • (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  have hshift : t • (1 : Matrix n n 𝕜) + A = cfc (fun r : ℝ ↦ t + r) A := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hinv : cfc (fun r : ℝ ↦ (t + r)⁻¹) A = (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
    rw [hshift, cfc_inv_of_spectrum_ne_zero hA.isHermitian]
    exact fun r hr ↦ by linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := rpowIntegrand₀₁_zero_right),
    rpowIntegrand₀₁_eq_sub hq.2.ne ht,
    cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (q - 1)) A, cfc_const_mul (t ^ q) _ A (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, hinv]

private lemma concaveOn_posDef_rpow_zero_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ A ^ q) := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · exact (concaveOn_const 1 TauCeti.convex_setOfPred_posDef).congr
      fun A hA ↦ (CFC.rpow_zero A hA.posSemidef.nonneg).symm
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · exact (concaveOn_id TauCeti.convex_setOfPred_posDef).congr
      fun A hA ↦ (CFC.rpow_one A hA.posSemidef.nonneg).symm
  · let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    let qnn : ℝ≥0 := ⟨q, hq0.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
      (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
    refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
    have hrep : ∀ {M : Matrix n n 𝕜}, M.PosDef →
        M ^ q = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
      change M ^ (qnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]
      exact (hμ M hM.posSemidef.nonneg).2
    have hint₁ : IntegrableOn (fun t ↦ a • cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) A₁) (Ioi 0) μ :=
      (hμ A₁ hA₁.posSemidef.nonneg).1.smul a
    have hint₂ : IntegrableOn (fun t ↦ b • cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) A₂) (Ioi 0) μ :=
      (hμ A₂ hA₂.posSemidef.nonneg).1.smul b
    rw [hrep hcomb, hrep hA₁, hrep hA₂, ← integral_smul, ← integral_smul,
      ← integral_add hint₁ hint₂]
    refine integral_mono_ae (hint₁.add hint₂) (hμ _ hcomb.posSemidef.nonneg).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    rw [cfcₙ_rpowIntegrand₀₁_eq (q := (qnn : ℝ)) hcomb.posSemidef ⟨hq0, hq1⟩ ht_pos,
      cfcₙ_rpowIntegrand₀₁_eq (q := (qnn : ℝ)) hA₁.posSemidef ⟨hq0, hq1⟩ ht_pos,
      cfcₙ_rpowIntegrand₀₁_eq (q := (qnn : ℝ)) hA₂.posSemidef ⟨hq0, hq1⟩ ht_pos]
    have htA₁ : (t • (1 : Matrix n n 𝕜) + A₁).PosDef :=
      (PosDef.one.smul ht_pos).add_posSemidef hA₁.posSemidef
    have htA₂ : (t • (1 : Matrix n n 𝕜) + A₂).PosDef :=
      (PosDef.one.smul ht_pos).add_posSemidef hA₂.posSemidef
    have hshift : a • (t • (1 : Matrix n n 𝕜) + A₁) + b • (t • (1 : Matrix n n 𝕜) + A₂) =
        t • 1 + (a • A₁ + b • A₂) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    have hinv_le := Matrix.convexOn_posDef_inv.2 htA₁ htA₂ ha hb hab
    rw [hshift] at hinv_le
    have hscaled := smul_le_smul_of_nonneg_left hinv_le (Real.rpow_nonneg ht_pos.le q)
    rw [smul_add, smul_comm (t ^ q) a, smul_comm (t ^ q) b] at hscaled
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_le_sub_left hscaled _

end Helpers

/-! ### Scaling identities for $\varphi^L_{p,q}$ -/

section Scaling

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Positive homogeneity scaling of $\varphi^L_{p,q}$ at `t • A`: for `p ≠ 1`, Hermitian `L` with
`0 ≤ (p - 1) • L`, contraction `H`, positive definite `A`, and `t > 0`,
`t ^ (-q) * phiTraceFun L H p q (t • A)` equals
`psiTraceFun (t ^ (1 - p) • (1 - Hᴴ * H + (p - 1) • L)) H (p - 1) (q / (p - 1)) A`. -/
theorem mul_phiTraceFun_smul {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p : ℝ} (hp : p ≠ 1)
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef) {t : ℝ}
    (ht : 0 < t) :
    t ^ (-q) * phiTraceFun L H p q (t • A) =
      psiTraceFun (t ^ (1 - p) • (1 - Hᴴ * H + (p - 1) • L)) H (p - 1) (q / (p - 1)) A := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have htA : (t • A).PosDef := hA.smul ht
  set K : Matrix n n 𝕜 := 1 - Hᴴ * H + (p - 1) • L
  set M : Matrix n n 𝕜 := K + Hᴴ * (t • A) ^ (p - 1) * H
  have hM : M.PosDef := posDef_one_sub_conjTranspose_mul_self_add_rpow L hpL hH htA
  have ht1p : 0 < t ^ (1 - p) := Real.rpow_pos_of_pos ht (1 - p)
  have hscale : t ^ (1 - p) • M = t ^ (1 - p) • K + Hᴴ * A ^ (p - 1) * H := by
    have hmul : t ^ (1 - p) * t ^ (p - 1) = 1 := by
      rw [← Real.rpow_add ht, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
    dsimp only [M]
    rw [smul_add, hA.smul_rpow ht (p - 1), Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmul,
      one_smul]
  have hexp : (1 - p) * (q / (p - 1)) = -q := by field_simp [hp1]; ring
  rw [phiTraceFun_eq_psiTraceFun hL hp hpL hH q htA, psiTraceFun_apply, psiTraceFun_apply,
    ← hscale, hM.smul_rpow ht1p (q / (p - 1)), ← Real.rpow_mul ht.le, hexp, trace_smul,
    RCLike.smul_re]

/-- Joint scaling of $\varphi^{t^{p-1} • L}_{p,q}(t • A)$: for `p ≠ 1`, Hermitian `L` with
`0 ≤ (p - 1) • L`, contraction `H`, positive definite `A`, and `t > 0`,
`t ^ (-q) * phiTraceFun (t ^ (p - 1) • L) H p q (t • A)` equals
`psiTraceFun (t ^ (1 - p) • (1 - Hᴴ * H) + (p - 1) • L) H (p - 1) (q / (p - 1)) A`. -/
theorem mul_phiTraceFun_smul_left_smul {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p : ℝ}
    (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef)
    {t : ℝ} (ht : 0 < t) :
    t ^ (-q) * phiTraceFun (t ^ (p - 1) • L) H p q (t • A) =
      psiTraceFun (t ^ (1 - p) • (1 - Hᴴ * H) + (p - 1) • L) H (p - 1) (q / (p - 1)) A := by
  have hLt : (t ^ (p - 1) • L).IsHermitian := hL.smul (IsSelfAdjoint.all _)
  have hpLt : ((p - 1) • (t ^ (p - 1) • L)).PosSemidef := by
    rw [smul_comm]
    exact hpL.smul (Real.rpow_pos_of_pos ht (p - 1)).le
  have hmul : t ^ (1 - p) * t ^ (p - 1) = 1 := by
    rw [← Real.rpow_add ht, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  rw [mul_phiTraceFun_smul hLt hp hpLt hH q hA ht]
  congr 1
  rw [smul_add, smul_comm (p - 1) (t ^ (p - 1)), smul_smul, hmul, one_smul]

end Scaling

/-! ### Connection with $\psi_{0,H}$ and literal-$A^p$ counterexamples -/

section ConnectionWithPsi

section Polymorphic

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma tendsto_mul_phiTraceFun_zero_smul {H' : Matrix n n 𝕜} (hH' : ‖H'‖ ≤ 1)
    {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (p - 1)) :
    ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ t in l, 0 < t) ∧
      ∀ {A : Matrix n n 𝕜}, A.PosDef →
        Tendsto (fun t ↦ t ^ (-q) * phiTraceFun 0 H' p q (t • A)) l
          (𝓝 (psiTraceFun 0 H' (p - 1) (q / (p - 1)) A)) := by
  obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ := exists_filter_tendsto_rpow_one_sub_zero hp
  refine ⟨l, hl_ne, ht_pos, fun {A} hA ↦ ?_⟩
  have hp0 : ((p - 1) • (0 : Matrix n n 𝕜)).PosSemidef := by rw [smul_zero]; exact PosSemidef.zero
  have h1H : (1 - H'ᴴ * H').PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H').mpr hH'
  have hP : (H'ᴴ * A ^ (p - 1) * H').PosSemidef :=
    (hA.rpow_posDef (p - 1)).posSemidef.conjTranspose_mul_mul_same H'
  have hF_psd : ∀ᶠ t in l,
      (t ^ (1 - p) • (1 - H'ᴴ * H') + H'ᴴ * A ^ (p - 1) * H').PosSemidef :=
    ht_pos.mono fun t ht ↦ (h1H.smul (Real.rpow_pos_of_pos ht (1 - p)).le).add hP
  have hM_lim : Tendsto
      (fun t : ℝ ↦ t ^ (1 - p) • (1 - H'ᴴ * H') + H'ᴴ * A ^ (p - 1) * H') l
      (𝓝 (H'ᴴ * A ^ (p - 1) * H')) := by
    simpa only [zero_smul, zero_add] using
      (ht_lim.smul_const (1 - H'ᴴ * H')).add_const (H'ᴴ * A ^ (p - 1) * H')
  have htr : Tendsto
      (fun t : ℝ ↦ RCLike.re
        ((t ^ (1 - p) • (1 - H'ᴴ * H') + H'ᴴ * A ^ (p - 1) * H') ^ (q / (p - 1))).trace) l
      (𝓝 (psiTraceFun 0 H' (p - 1) (q / (p - 1)) A)) := by
    rw [psiTraceFun_zero_left]
    exact (continuous_re_trace.tendsto _).comp (tendsto_rpow_of_pos hqp hF_psd hP hM_lim)
  refine htr.congr' (ht_pos.mono fun t ht ↦ ?_)
  dsimp only
  have heq := mul_phiTraceFun_smul isHermitian_zero hp hp0 hH' q hA ht
  rw [smul_zero, add_zero, psiTraceFun_apply] at heq
  exact heq.symm

/-- If `phiTraceFun 0 H' p q` is convex on positive definite matrices for every contraction `H'`
and `0 < q / (p - 1)` (`p ≠ 1`), then `psiTraceFun 0 H (p - 1) (q / (p - 1))` is convex on
positive definite matrices for every matrix `H`. -/
theorem convexOn_psiTraceFun_zero_of_phiTraceFun {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (p - 1))
    (hphi : ∀ H' : Matrix n n 𝕜, ‖H'‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun 0 H' p q))
    (H : Matrix n n 𝕜) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 H (p - 1) (q / (p - 1))) := by
  let c : ℝ := ‖H‖ + 1
  have hc : 0 < c := by positivity
  have hH' : ‖c⁻¹ • H‖ ≤ 1 := norm_inv_smul_add_one_le_one H
  obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ := tendsto_mul_phiTraceFun_zero_smul hH' hp hqp
  have hcontr : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (psiTraceFun 0 (c⁻¹ • H) (p - 1) (q / (p - 1))) :=
    TauCeti.convexOn_of_tendsto
      (ht_pos.mono fun _ ht ↦ convexOn_smul_phiTraceFun ht (hphi (c⁻¹ • H) hH'))
      fun _ hA ↦ ht_lim hA
  refine (hcontr.smul (Real.rpow_nonneg hc.le (2 * (q / (p - 1))))).congr fun A hA ↦ ?_
  have h := (psiTraceFun_zero_smul_left (c⁻¹ • H) hc.le (p - 1) (q / (p - 1)) hA).symm
  rwa [smul_inv_smul₀ hc.ne' H] at h

/-- If `phiTraceFun 0 H' p q` is concave on positive definite matrices for every contraction `H'`
and `0 < q / (p - 1)` (`p ≠ 1`), then `psiTraceFun 0 H (p - 1) (q / (p - 1))` is concave on
positive definite matrices for every matrix `H`. -/
theorem concaveOn_psiTraceFun_zero_of_phiTraceFun {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (p - 1))
    (hphi : ∀ H' : Matrix n n 𝕜, ‖H'‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun 0 H' p q))
    (H : Matrix n n 𝕜) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 H (p - 1) (q / (p - 1))) := by
  let c : ℝ := ‖H‖ + 1
  have hc : 0 < c := by positivity
  have hH' : ‖c⁻¹ • H‖ ≤ 1 := norm_inv_smul_add_one_le_one H
  obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ := tendsto_mul_phiTraceFun_zero_smul hH' hp hqp
  have hcontr : ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (psiTraceFun 0 (c⁻¹ • H) (p - 1) (q / (p - 1))) :=
    concaveOn_real_of_tendsto
      (ht_pos.mono fun _ ht ↦ concaveOn_smul_phiTraceFun ht (hphi (c⁻¹ • H) hH'))
      fun _ hA ↦ ht_lim hA
  refine (hcontr.smul (Real.rpow_nonneg hc.le (2 * (q / (p - 1))))).congr fun A hA ↦ ?_
  have h := (psiTraceFun_zero_smul_left (c⁻¹ • H) hc.le (p - 1) (q / (p - 1)) hA).symm
  rwa [smul_inv_smul₀ hc.ne' H] at h

end Polymorphic

/-- Repaired dimension-universal convexity equivalence between $\varphi^L_{p,q}$ and
$A \mapsto \mathrm{Re}\,\mathrm{tr}((H^* A^{p-1} H)^{q/(p-1)})$ when `p ≠ 1` and
`0 < q / (p - 1)`. -/
theorem forall_convexOn_phiTraceFun_iff_psiTraceFun_zero {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (p - 1)) :
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → ((p - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun L H p q)) ↔
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) 𝕜),
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef}
        (psiTraceFun 0 H (p - 1) (q / (p - 1)))) := by
  refine ⟨fun h m H ↦ convexOn_psiTraceFun_zero_of_phiTraceFun hp hqp
    (fun H' hH' ↦ h m 0 H' isHermitian_zero (by rw [smul_zero]; exact PosSemidef.zero) hH') H,
    fun h m L H hL hpL hH ↦ ?_⟩
  have hpsi := (forall_convexOn_psiTraceFun_iff_zero (𝕜 := 𝕜) (p - 1) hqp).mpr h
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  refine (hpsi m (1 - Hᴴ * H + (p - 1) • L) H (h1H.add hpL)).congr fun A hA ↦ ?_
  exact (phiTraceFun_eq_psiTraceFun hL hp hpL hH q hA).symm

/-- Repaired dimension-universal concavity equivalence between $\varphi^L_{p,q}$ and
$A \mapsto \mathrm{Re}\,\mathrm{tr}((H^* A^{p-1} H)^{q/(p-1)})$ when `p ≠ 1` and
`0 < q / (p - 1)`. -/
theorem forall_concaveOn_phiTraceFun_iff_psiTraceFun_zero {𝕜 : Type*} [RCLike 𝕜]
    {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (p - 1)) :
    (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → ((p - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun L H p q)) ↔
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin m) 𝕜),
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef}
        (psiTraceFun 0 H (p - 1) (q / (p - 1)))) := by
  refine ⟨fun h m H ↦ concaveOn_psiTraceFun_zero_of_phiTraceFun hp hqp
    (fun H' hH' ↦ h m 0 H' isHermitian_zero (by rw [smul_zero]; exact PosSemidef.zero) hH') H,
    fun h m L H hL hpL hH ↦ ?_⟩
  have hpsi := (forall_concaveOn_psiTraceFun_iff_zero (𝕜 := 𝕜) (p - 1) hqp).mpr h
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  refine (hpsi m (1 - Hᴴ * H + (p - 1) • L) H (h1H.add hpL)).congr fun A hA ↦ ?_
  exact (phiTraceFun_eq_psiTraceFun hL hp hpL hH q hA).symm

/-- At `(p, q) = (2, 1)`, `phiTraceFun L H 2 1` is affine on positive definite matrices and hence
concave for every Hermitian `L` with `0 ≤ (2 - 1) • L` and every contraction `H`. -/
theorem concaveOn_phiTraceFun_two_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {L H : Matrix n n 𝕜} (hL : L.IsHermitian) (hpL : (((2 : ℝ) - 1) • L).PosSemidef)
    (hH : ‖H‖ ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H 2 1) := by
  set K : Matrix n n 𝕜 := 1 - Hᴴ * H + L
  have hval : ∀ {A : Matrix n n 𝕜}, A.PosDef →
      phiTraceFun L H 2 1 A = RCLike.re K.trace + RCLike.re (Hᴴ * A * H).trace := by
    intro A hA
    have hM := posDef_one_sub_conjTranspose_mul_self_add_rpow L hpL hH hA
    rw [phiTraceFun_eq_psiTraceFun hL (by norm_num) hpL hH 1 hA, psiTraceFun_apply,
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, CFC.rpow_one _ hM.posSemidef.nonneg,
      show (2 : ℝ) - 1 = 1 by norm_num, one_smul, CFC.rpow_one A hA.posSemidef.nonneg,
      trace_add, map_add]
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  rw [hval hcomb, hval hA₁, hval hA₂]
  have hlin : RCLike.re (Hᴴ * (a • A₁ + b • A₂) * H).trace =
      a * RCLike.re (Hᴴ * A₁ * H).trace + b * RCLike.re (Hᴴ * A₂ * H).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, trace_add, trace_smul, trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
  rw [hlin]
  simp only [smul_eq_mul]
  have hK : RCLike.re K.trace = a * RCLike.re K.trace + b * RCLike.re K.trace := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Counterexample in $2 \times 2$ real matrices at $(p, q) = (2, 1)$ (`q / (p - 1) = 1 > 0`):
$\varphi^L_{2,1}$ is concave for all dimensions, admissible $L$, and contractions $H$, whereas
$A \mapsto \mathrm{tr}((H^* A^2 H)^1)$ (`psiTraceFun 0 1 2 1`) fails concavity on positive
definite $2 \times 2$ matrices. -/
theorem not_concaveOn_psiTraceFun_two_one_fin_two :
    (0 : ℝ) < (1 : ℝ) / (2 - 1) ∧
      (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) ℝ),
        L.IsHermitian → (((2 : ℝ) - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
        ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) ℝ | A.PosDef} (phiTraceFun L H 2 1)) ∧
      ¬ ConcaveOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 0 1 2 1) := by
  refine ⟨by norm_num, fun m L H hL hpL hH ↦ concaveOn_phiTraceFun_two_one hL hpL hH, ?_⟩
  intro hconc
  have hval : ∀ {c : ℝ}, 0 < c →
      psiTraceFun (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 2 1 (c • 1) = 2 * c ^ 2 := by
    intro c hc
    have hpow : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (2 : ℝ) = (c ^ 2) • 1 := by
      rw [PosDef.one.smul_rpow hc 2, CFC.one_rpow, Real.rpow_two]
    have hpos : ((c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      PosDef.one.smul (sq_pos_of_pos hc)
    rw [psiTraceFun_zero_left, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hpow,
      CFC.rpow_one _ hpos.posSemidef.nonneg, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, RCLike.re_to_real]
    ring
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have h3 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul (by norm_num)
  have hineq := hconc.2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 2 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [smul_smul, ← add_smul]; norm_num
  have hval1 : psiTraceFun (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 2 1 1 = 2 * (1 : ℝ) ^ 2 := by
    simpa only [one_smul] using hval (by norm_num : (0 : ℝ) < 1)
  rw [hmid, hval (by norm_num : (0 : ℝ) < 2), hval1, hval (by norm_num : (0 : ℝ) < 3)] at hineq
  norm_num at hineq

/-- At `(p, q) = (1 / 2, -(1 / 2))`, `phiTraceFun L H (1 / 2) (-(1 / 2))` is convex on positive
definite matrices for every Hermitian `L` with `0 ≤ (1 / 2 - 1) • L` and every contraction `H`. -/
theorem convexOn_phiTraceFun_half_neg_half {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {L H : Matrix n n 𝕜} (hL : L.IsHermitian) (hpL : (((1 / 2 : ℝ) - 1) • L).PosSemidef)
    (hH : ‖H‖ ≤ 1) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H (1 / 2) (-(1 / 2))) := by
  set K : Matrix n n 𝕜 := 1 - Hᴴ * H + (1 / 2 - 1 : ℝ) • L
  have hval : ∀ {A : Matrix n n 𝕜}, A.PosDef →
      phiTraceFun L H (1 / 2) (-(1 / 2)) A =
        RCLike.re K.trace + RCLike.re (Hᴴ * A ^ (-(1 / 2 : ℝ)) * H).trace := by
    intro A hA
    have hM := posDef_one_sub_conjTranspose_mul_self_add_rpow L hpL hH hA
    rw [phiTraceFun_eq_psiTraceFun hL (by norm_num) hpL hH (-(1 / 2)) hA, psiTraceFun_apply,
      show (-(1 / 2 : ℝ)) / (1 / 2 - 1) = 1 by norm_num, CFC.rpow_one _ hM.posSemidef.nonneg,
      trace_add, map_add, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    dsimp only [K]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  have hrpow := Matrix.convexOn_posDef_rpow_neg_one_zero (n := n) (𝕜 := 𝕜)
    (p := -(1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  rw [hval hcomb, hval hA₁, hval hA₂]
  have htr := re_trace_mono (conjTranspose_mul_mul_mono H (hrpow.2 hA₁ hA₂ ha hb hab))
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, trace_add, trace_smul, trace_smul, map_add, RCLike.smul_re,
    RCLike.smul_re] at htr
  simp only [smul_eq_mul] at htr ⊢
  have hK : RCLike.re K.trace = a * RCLike.re K.trace + b * RCLike.re K.trace := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Counterexample in $2 \times 2$ real matrices at $(p, q) = (1/2, -1/2)$
(`q / (p - 1) = 1 > 0`): $\varphi^L_{1/2, -1/2}$ is convex for all dimensions, admissible $L$, and
contractions $H$, whereas $A \mapsto \mathrm{tr}((H^* A^{1/2} H)^1)$
(`psiTraceFun 0 1 (1 / 2) 1`) fails convexity on positive definite $2 \times 2$ matrices. -/
theorem not_convexOn_psiTraceFun_half_neg_half_fin_two :
    (0 : ℝ) < (-(1 / 2 : ℝ)) / (1 / 2 - 1) ∧
      (∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) ℝ),
        L.IsHermitian → (((1 / 2 : ℝ) - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
        ConvexOn ℝ {A : Matrix (Fin m) (Fin m) ℝ | A.PosDef}
          (phiTraceFun L H (1 / 2) (-(1 / 2)))) ∧
      ¬ ConvexOn ℝ {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} (psiTraceFun 0 1 (1 / 2) 1) := by
  refine ⟨by norm_num, fun m L H hL hpL hH ↦ convexOn_phiTraceFun_half_neg_half hL hpL hH, ?_⟩
  intro hconv
  have hval : ∀ {c : ℝ}, 0 < c →
      psiTraceFun (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 2) 1 (c • 1) = 2 * Real.sqrt c := by
    intro c hc
    have hpow : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt c • 1 := by
      rw [PosDef.one.smul_rpow hc (1 / 2), CFC.one_rpow, ← Real.sqrt_eq_rpow]
    have hpos : (Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
      PosDef.one.smul (Real.sqrt_pos.mpr hc)
    rw [psiTraceFun_zero_left, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hpow,
      CFC.rpow_one _ hpos.posSemidef.nonneg, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul, RCLike.re_to_real]
    ring
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have h9 : ((9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul (by norm_num)
  have hineq := hconv.2 h1 h9 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 / 2 : ℝ) • ((9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [smul_smul, ← add_smul]; norm_num
  have hval1 : psiTraceFun (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 2) 1 1 = 2 * Real.sqrt 1 := by
    simpa only [one_smul] using hval (by norm_num : (0 : ℝ) < 1)
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hmid, hval (by norm_num : (0 : ℝ) < 5), hval1, hval (by norm_num : (0 : ℝ) < 9),
    Real.sqrt_one, hsqrt9] at hineq
  simp only [smul_eq_mul] at hineq
  have hle : Real.sqrt 5 ≤ 2 := by linarith
  have hsq : (Real.sqrt 5) ^ 2 ≤ (2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg 5) hle 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end ConnectionWithPsi

/-! ### Reflection symmetry $(p, L) \mapsto (2 - p, -L)$ -/

section Symmetry

section Polymorphic

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Pointwise inversion identity for invertible `H`, `p ≠ 1`, and positive definite `A`:
`psiTraceFun 0 H (1 - p) (q / (1 - p)) A = psiTraceFun 0 (Hᴴ)⁻¹ (p - 1) (q / (p - 1)) A`. -/
theorem psiTraceFun_zero_one_sub_eq_inv_conjTranspose {H A : Matrix n n 𝕜} (hHu : IsUnit H)
    {p : ℝ} (hp : p ≠ 1) (q : ℝ) (hA : A.PosDef) :
    psiTraceFun 0 H (1 - p) (q / (1 - p)) A =
      psiTraceFun 0 (Hᴴ)⁻¹ (p - 1) (q / (p - 1)) A := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  set B : Matrix n n 𝕜 := A ^ (1 - p)
  have hB : B.PosDef := hA.rpow_posDef (1 - p)
  set M : Matrix n n 𝕜 := Hᴴ * B * H
  have hM : M.PosDef := hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hHu)
  have hBmul : A ^ (p - 1) * B = 1 := by
    dsimp only [B]
    rw [← CFC.rpow_add hA.isUnit, show p - 1 + (1 - p) = 0 by ring,
      CFC.rpow_zero A hA.posSemidef.nonneg]
  have hHdet : IsUnit H.det := isUnit_det_of_isUnit hHu
  have hHct_det : IsUnit Hᴴ.det := by rw [det_conjTranspose]; exact hHdet.star
  set X : Matrix n n 𝕜 := (Hᴴ)⁻¹ᴴ * A ^ (p - 1) * (Hᴴ)⁻¹
  have hprod : X * M = 1 := by
    dsimp only [X, M]
    rw [Matrix.conjTranspose_nonsing_inv, conjTranspose_conjTranspose]
    calc
      (H⁻¹ * A ^ (p - 1) * (Hᴴ)⁻¹) * (Hᴴ * B * H)
          = H⁻¹ * A ^ (p - 1) * ((Hᴴ)⁻¹ * Hᴴ) * B * H := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * (A ^ (p - 1) * B) * H := by
          rw [Matrix.nonsing_inv_mul _ hHct_det, Matrix.mul_one, Matrix.mul_assoc H⁻¹]
      _ = H⁻¹ * H := by rw [hBmul, Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ hHdet
  have hinv_eq : X = M⁻¹ := by
    calc
      X = (X * M) * M⁻¹ := by
        rw [Matrix.mul_assoc X M M⁻¹, Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hM.isUnit),
          Matrix.mul_one]
      _ = M⁻¹ := by rw [hprod, Matrix.one_mul]
  have hexp : -(q / (p - 1)) = q / (1 - p) := by field_simp [hp1, h1p]; ring
  rw [psiTraceFun_zero_left, psiTraceFun_zero_left]
  change RCLike.re (M ^ (q / (1 - p))).trace = RCLike.re (X ^ (q / (p - 1))).trace
  rw [hinv_eq, ← hM.rpow_neg (q / (p - 1)), hexp]

private lemma tendsto_mul_phiTraceFun_zero_smul_of_isUnit {K' : Matrix n n 𝕜} (hK' : ‖K'‖ ≤ 1)
    (hK'u : IsUnit K') {p : ℝ} (hp : p ≠ 1) (q : ℝ) :
    ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ t in l, 0 < t) ∧
      ∀ {A : Matrix n n 𝕜}, A.PosDef →
        Tendsto (fun t ↦ t ^ (-q) * phiTraceFun 0 K' p q (t • A)) l
          (𝓝 (psiTraceFun 0 K' (p - 1) (q / (p - 1)) A)) := by
  obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ := exists_filter_tendsto_rpow_one_sub_zero hp
  refine ⟨l, hl_ne, ht_pos, fun {A} hA ↦ ?_⟩
  have hp0 : ((p - 1) • (0 : Matrix n n 𝕜)).PosSemidef := by rw [smul_zero]; exact PosSemidef.zero
  have h1K : (1 - K'ᴴ * K').PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one K').mpr hK'
  have hP : (K'ᴴ * A ^ (p - 1) * K').PosDef :=
    (hA.rpow_posDef (p - 1)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hK'u)
  have hF_pd : ∀ᶠ t in l,
      (t ^ (1 - p) • (1 - K'ᴴ * K') + K'ᴴ * A ^ (p - 1) * K').PosDef :=
    ht_pos.mono fun t ht ↦
      PosDef.posSemidef_add (h1K.smul (Real.rpow_pos_of_pos ht (1 - p)).le) hP
  have hM_lim : Tendsto
      (fun t : ℝ ↦ t ^ (1 - p) • (1 - K'ᴴ * K') + K'ᴴ * A ^ (p - 1) * K') l
      (𝓝 (K'ᴴ * A ^ (p - 1) * K')) := by
    simpa only [zero_smul, zero_add] using
      (ht_lim.smul_const (1 - K'ᴴ * K')).add_const (K'ᴴ * A ^ (p - 1) * K')
  have htr : Tendsto
      (fun t : ℝ ↦ RCLike.re
        ((t ^ (1 - p) • (1 - K'ᴴ * K') + K'ᴴ * A ^ (p - 1) * K') ^ (q / (p - 1))).trace) l
      (𝓝 (psiTraceFun 0 K' (p - 1) (q / (p - 1)) A)) := by
    rw [psiTraceFun_zero_left]
    exact (continuous_re_trace.tendsto _).comp
      (tendsto_rpow_of_posDef (q / (p - 1)) hF_pd hP hM_lim)
  refine htr.congr' (ht_pos.mono fun t ht ↦ ?_)
  dsimp only
  have heq := mul_phiTraceFun_smul isHermitian_zero hp hp0 hK' q hA ht
  rw [smul_zero, add_zero, psiTraceFun_apply] at heq
  exact heq.symm

private lemma tendsto_psiTraceFun_zero_add_smul_one (H : Matrix n n 𝕜) (r : ℝ) {s : ℝ}
    (hs : 0 < s) {A : Matrix n n 𝕜} (hA : A.PosDef) :
    Tendsto (fun ε : ℝ ↦ psiTraceFun 0 (H + ε • 1) r s A) (𝓝[>] 0)
      (𝓝 (psiTraceFun 0 H r s A)) := by
  have hH_lim : Tendsto (fun ε : ℝ ↦ H + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 H) := by
    have h0 : Tendsto (fun ε : ℝ ↦ H + ε • (1 : Matrix n n 𝕜)) (𝓝 0) (𝓝 H) := by
      simpa using tendsto_const_nhds.add
        ((continuous_id.tendsto (0 : ℝ)).smul_const (1 : Matrix n n 𝕜))
    exact h0.mono_left nhdsWithin_le_nhds
  have hinner_lim : Tendsto
      (fun ε : ℝ ↦ (H + ε • (1 : Matrix n n 𝕜))ᴴ * A ^ r * (H + ε • 1)) (𝓝[>] 0)
      (𝓝 (Hᴴ * A ^ r * H)) :=
    (((continuous_id.matrix_conjTranspose.tendsto H).comp hH_lim).mul_const (A ^ r)).mul hH_lim
  have hF_psd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((H + ε • (1 : Matrix n n 𝕜))ᴴ * A ^ r * (H + ε • 1)).PosSemidef :=
    Filter.Eventually.of_forall fun ε ↦
      (hA.rpow_posDef r).posSemidef.conjTranspose_mul_mul_same (H + ε • 1)
  have hP_psd : (Hᴴ * A ^ r * H).PosSemidef :=
    (hA.rpow_posDef r).posSemidef.conjTranspose_mul_mul_same H
  simp_rw [psiTraceFun_zero_left]
  exact (continuous_re_trace.tendsto _).comp (tendsto_rpow_of_pos hs hF_psd hP_psd hinner_lim)

/-- If `phiTraceFun 0 H' p q` is convex on positive definite matrices for every contraction `H'`
and `0 < q / (1 - p)` (`p ≠ 1`), then `psiTraceFun 0 H (1 - p) (q / (1 - p))` is convex on
positive definite matrices for every matrix `H`. -/
theorem convexOn_psiTraceFun_zero_one_sub_of_phiTraceFun {p q : ℝ} (hp : p ≠ 1)
    (hqp : 0 < q / (1 - p))
    (hphi : ∀ H' : Matrix n n 𝕜, ‖H'‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun 0 H' p q))
    (H : Matrix n n 𝕜) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 H (1 - p) (q / (1 - p))) := by
  have hunit_1mp : ∀ K : Matrix n n 𝕜, IsUnit K →
      ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 K (1 - p) (q / (1 - p))) := by
    intro K hKu
    let Q : Matrix n n 𝕜 := (Kᴴ)⁻¹
    have hQu : IsUnit Q := by
      rw [isUnit_iff_isUnit_det, det_nonsing_inv, det_conjTranspose]
      exact (isUnit_det_of_isUnit hKu).star.ringInverse
    let c : ℝ := ‖Q‖ + 1
    have hc : 0 < c := by positivity
    have hQ' : ‖c⁻¹ • Q‖ ≤ 1 := norm_inv_smul_add_one_le_one Q
    obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ :=
      tendsto_mul_phiTraceFun_zero_smul_of_isUnit hQ' (isUnit_smul_of_pos (inv_pos.mpr hc) hQu)
        hp q
    have hcontr : ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
        (psiTraceFun 0 (c⁻¹ • Q) (p - 1) (q / (p - 1))) :=
      TauCeti.convexOn_of_tendsto
        (ht_pos.mono fun _ ht ↦ convexOn_smul_phiTraceFun ht (hphi (c⁻¹ • Q) hQ'))
        fun _ hA ↦ ht_lim hA
    refine (hcontr.smul (Real.rpow_nonneg hc.le (2 * (q / (p - 1))))).congr fun A hA ↦ ?_
    rw [psiTraceFun_zero_one_sub_eq_inv_conjTranspose hKu hp q hA]
    have h := (psiTraceFun_zero_smul_left (c⁻¹ • Q) hc.le (p - 1) (q / (p - 1)) hA).symm
    rwa [smul_inv_smul₀ hc.ne' Q] at h
  exact TauCeti.convexOn_of_tendsto
    ((eventually_isUnit_add_smul_one H).mono fun ε hε ↦ hunit_1mp (H + ε • 1) hε)
    fun _ hA ↦ tendsto_psiTraceFun_zero_add_smul_one H (1 - p) hqp hA

/-- If `phiTraceFun 0 H' p q` is concave on positive definite matrices for every contraction `H'`
and `0 < q / (1 - p)` (`p ≠ 1`), then `psiTraceFun 0 H (1 - p) (q / (1 - p))` is concave on
positive definite matrices for every matrix `H`. -/
theorem concaveOn_psiTraceFun_zero_one_sub_of_phiTraceFun {p q : ℝ} (hp : p ≠ 1)
    (hqp : 0 < q / (1 - p))
    (hphi : ∀ H' : Matrix n n 𝕜, ‖H'‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun 0 H' p q))
    (H : Matrix n n 𝕜) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 H (1 - p) (q / (1 - p))) := by
  have hunit_1mp : ∀ K : Matrix n n 𝕜, IsUnit K →
      ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun 0 K (1 - p) (q / (1 - p))) := by
    intro K hKu
    let Q : Matrix n n 𝕜 := (Kᴴ)⁻¹
    have hQu : IsUnit Q := by
      rw [isUnit_iff_isUnit_det, det_nonsing_inv, det_conjTranspose]
      exact (isUnit_det_of_isUnit hKu).star.ringInverse
    let c : ℝ := ‖Q‖ + 1
    have hc : 0 < c := by positivity
    have hQ' : ‖c⁻¹ • Q‖ ≤ 1 := norm_inv_smul_add_one_le_one Q
    obtain ⟨l, hl_ne, ht_pos, ht_lim⟩ :=
      tendsto_mul_phiTraceFun_zero_smul_of_isUnit hQ' (isUnit_smul_of_pos (inv_pos.mpr hc) hQu)
        hp q
    have hcontr : ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
        (psiTraceFun 0 (c⁻¹ • Q) (p - 1) (q / (p - 1))) :=
      concaveOn_real_of_tendsto
        (ht_pos.mono fun _ ht ↦ concaveOn_smul_phiTraceFun ht (hphi (c⁻¹ • Q) hQ'))
        fun _ hA ↦ ht_lim hA
    refine (hcontr.smul (Real.rpow_nonneg hc.le (2 * (q / (p - 1))))).congr fun A hA ↦ ?_
    rw [psiTraceFun_zero_one_sub_eq_inv_conjTranspose hKu hp q hA]
    have h := (psiTraceFun_zero_smul_left (c⁻¹ • Q) hc.le (p - 1) (q / (p - 1)) hA).symm
    rwa [smul_inv_smul₀ hc.ne' Q] at h
  exact concaveOn_real_of_tendsto
    ((eventually_isUnit_add_smul_one H).mono fun ε hε ↦ hunit_1mp (H + ε • 1) hε)
    fun _ hA ↦ tendsto_psiTraceFun_zero_add_smul_one H (1 - p) hqp hA

/-- Polymorphic reflection symmetry for convexity: if `phiTraceFun 0 H' p q` is convex for all
contractions `H'` on `n ⊕ n` and `0 < q / (1 - p)` (`p ≠ 1`), then `phiTraceFun (-L) H (2 - p) q`
is convex on positive definite `n × n` matrices for every Hermitian `L` with
`0 ≤ (p - 1) • L` and contraction `H`. -/
theorem convexOn_phiTraceFun_two_sub_of_sum {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (1 - p))
    (hsum : ∀ H' : Matrix (n ⊕ n) (n ⊕ n) 𝕜, ‖H'‖ ≤ 1 →
      ConvexOn ℝ {B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 | B.PosDef} (phiTraceFun 0 H' p q))
    {L H : Matrix n n 𝕜} (hL : L.IsHermitian) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun (-L) H (2 - p) q) := by
  have h2p : 2 - p ≠ 1 := by intro h; apply hp; linarith
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef := h1H.add hpL
  have hzero := convexOn_psiTraceFun_zero_one_sub_of_phiTraceFun hp hqp hsum
    (fromBlocks (CFC.sqrt (1 - Hᴴ * H + (p - 1) • L)) 0 H 0)
  have hpsi := convexOn_psiTraceFun_of_zero_block hK hqp hzero
  have heq : ((2 - p) - 1) • (-L) = (p - 1) • L := by
    rw [smul_neg, show (2 - p) - 1 = -(p - 1) by ring, neg_smul, neg_neg]
  have hpL' : (((2 - p) - 1) • (-L)).PosSemidef := heq ▸ hpL
  refine hpsi.congr fun A hA ↦ ?_
  rw [phiTraceFun_eq_psiTraceFun hL.neg h2p hpL' hH q hA, heq,
    show (2 - p) - 1 = 1 - p by ring]

/-- Polymorphic reflection symmetry for concavity: if `phiTraceFun 0 H' p q` is concave for all
contractions `H'` on `n ⊕ n` and `0 < q / (1 - p)` (`p ≠ 1`), then `phiTraceFun (-L) H (2 - p) q`
is concave on positive definite `n × n` matrices for every Hermitian `L` with
`0 ≤ (p - 1) • L` and contraction `H`. -/
theorem concaveOn_phiTraceFun_two_sub_of_sum {p q : ℝ} (hp : p ≠ 1) (hqp : 0 < q / (1 - p))
    (hsum : ∀ H' : Matrix (n ⊕ n) (n ⊕ n) 𝕜, ‖H'‖ ≤ 1 →
      ConcaveOn ℝ {B : Matrix (n ⊕ n) (n ⊕ n) 𝕜 | B.PosDef} (phiTraceFun 0 H' p q))
    {L H : Matrix n n 𝕜} (hL : L.IsHermitian) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun (-L) H (2 - p) q) := by
  have h2p : 2 - p ≠ 1 := by intro h; apply hp; linarith
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef := h1H.add hpL
  have hzero := concaveOn_psiTraceFun_zero_one_sub_of_phiTraceFun hp hqp hsum
    (fromBlocks (CFC.sqrt (1 - Hᴴ * H + (p - 1) • L)) 0 H 0)
  have hpsi := concaveOn_psiTraceFun_of_zero_block hK hqp hzero
  have heq : ((2 - p) - 1) • (-L) = (p - 1) • L := by
    rw [smul_neg, show (2 - p) - 1 = -(p - 1) by ring, neg_smul, neg_neg]
  have hpL' : (((2 - p) - 1) • (-L)).PosSemidef := heq ▸ hpL
  refine hpsi.congr fun A hA ↦ ?_
  rw [phiTraceFun_eq_psiTraceFun hL.neg h2p hpL' hH q hA, heq,
    show (2 - p) - 1 = 1 - p by ring]

end Polymorphic

/-- Dimension-universal reflection symmetry for convexity: if `phiTraceFun L H p q` is convex
across all dimensions, admissible `L`, and contractions `H` and `0 < q / (1 - p)` (`p ≠ 1`), then
`phiTraceFun (-L) H (2 - p) q` is convex across all dimensions, admissible `L`, and contractions
`H`. -/
theorem forall_convexOn_phiTraceFun_two_sub {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hp : p ≠ 1)
    (hqp : 0 < q / (1 - p))
    (hphi : ∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → ((p - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun L H p q)) :
    ∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → (((2 - p) - 1) • (-L)).PosSemidef → ‖H‖ ≤ 1 →
      ConvexOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun (-L) H (2 - p) q) := by
  intro m L H hL hpL' hH
  have h2p : 2 - p ≠ 1 := by intro h; apply hp; linarith
  have hpsi0 : ∀ (k : ℕ) (K : Matrix (Fin k) (Fin k) 𝕜),
      ConvexOn ℝ {A : Matrix (Fin k) (Fin k) 𝕜 | A.PosDef}
        (psiTraceFun 0 K (1 - p) (q / (1 - p))) :=
    fun k K ↦ convexOn_psiTraceFun_zero_one_sub_of_phiTraceFun hp hqp
      (fun H' hH' ↦ hphi k 0 H' isHermitian_zero (by rw [smul_zero]; exact PosSemidef.zero) hH') K
  have hpsi := (forall_convexOn_psiTraceFun_iff_zero (𝕜 := 𝕜) (1 - p) hqp).mpr hpsi0
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  refine (hpsi m (1 - Hᴴ * H + ((2 - p) - 1) • (-L)) H (h1H.add hpL')).congr fun A hA ↦ ?_
  simpa [show (2 - p) - 1 = 1 - p by ring] using
    (phiTraceFun_eq_psiTraceFun hL.neg h2p hpL' hH q hA).symm

/-- Dimension-universal reflection symmetry for concavity: if `phiTraceFun L H p q` is concave
across all dimensions, admissible `L`, and contractions `H` and `0 < q / (1 - p)` (`p ≠ 1`), then
`phiTraceFun (-L) H (2 - p) q` is concave across all dimensions, admissible `L`, and contractions
`H`. -/
theorem forall_concaveOn_phiTraceFun_two_sub {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hp : p ≠ 1)
    (hqp : 0 < q / (1 - p))
    (hphi : ∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → ((p - 1) • L).PosSemidef → ‖H‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun L H p q)) :
    ∀ (m : ℕ) (L H : Matrix (Fin m) (Fin m) 𝕜),
      L.IsHermitian → (((2 - p) - 1) • (-L)).PosSemidef → ‖H‖ ≤ 1 →
      ConcaveOn ℝ {A : Matrix (Fin m) (Fin m) 𝕜 | A.PosDef} (phiTraceFun (-L) H (2 - p) q) := by
  intro m L H hL hpL' hH
  have h2p : 2 - p ≠ 1 := by intro h; apply hp; linarith
  have hpsi0 : ∀ (k : ℕ) (K : Matrix (Fin k) (Fin k) 𝕜),
      ConcaveOn ℝ {A : Matrix (Fin k) (Fin k) 𝕜 | A.PosDef}
        (psiTraceFun 0 K (1 - p) (q / (1 - p))) :=
    fun k K ↦ concaveOn_psiTraceFun_zero_one_sub_of_phiTraceFun hp hqp
      (fun H' hH' ↦ hphi k 0 H' isHermitian_zero (by rw [smul_zero]; exact PosSemidef.zero) hH') K
  have hpsi := (forall_concaveOn_psiTraceFun_iff_zero (𝕜 := 𝕜) (1 - p) hqp).mpr hpsi0
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  refine (hpsi m (1 - Hᴴ * H + ((2 - p) - 1) • (-L)) H (h1H.add hpL')).congr fun A hA ↦ ?_
  simpa [show (2 - p) - 1 = 1 - p by ring] using
    (phiTraceFun_eq_psiTraceFun hL.neg h2p hpL' hH q hA).symm

end Symmetry

/-! ### Operator concavity of $(K + H^* A^p H)^s$ and trace consequences -/

section OperatorConcavity

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma inv_one_add_conjTranspose_rpow_eq {M A : Matrix n n 𝕜} (hMu : IsUnit M)
    (p : ℝ) (hA : A.PosDef) :
    (1 + Mᴴ * A ^ p * M)⁻¹ = 1 - (M⁻¹ * A ^ (-p) * (M⁻¹)ᴴ + 1)⁻¹ := by
  set C : Matrix n n 𝕜 := Mᴴ * A ^ p * M
  set B : Matrix n n 𝕜 := M⁻¹ * A ^ (-p) * (M⁻¹)ᴴ
  have hMdet : IsUnit M.det := isUnit_det_of_isUnit hMu
  have hMct_det : IsUnit Mᴴ.det := by rw [det_conjTranspose]; exact hMdet.star
  have hMinv_u : IsUnit (M⁻¹)ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose, det_nonsing_inv]
    exact hMdet.ringInverse.star
  have hB : B.PosDef := by
    have hBeq : B = ((M⁻¹)ᴴ)ᴴ * A ^ (-p) * (M⁻¹)ᴴ := by rw [conjTranspose_conjTranspose]
    rw [hBeq]
    exact (hA.rpow_posDef (-p)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hMinv_u)
  have hB1 : (B + 1).PosDef := hB.add_posSemidef PosDef.one.posSemidef
  have h1C : (1 + C).PosDef :=
    PosDef.one.add_posSemidef ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same M)
  have hAp : A ^ p * A ^ (-p) = 1 := by
    rw [← CFC.rpow_add hA.isUnit, add_neg_cancel, CFC.rpow_zero A hA.posSemidef.nonneg]
  have hCB : C * B = 1 := by
    dsimp only [C, B]
    calc
      (Mᴴ * A ^ p * M) * (M⁻¹ * A ^ (-p) * (M⁻¹)ᴴ)
          = Mᴴ * A ^ p * (M * M⁻¹) * A ^ (-p) * (M⁻¹)ᴴ := by simp only [Matrix.mul_assoc]
      _ = Mᴴ * (A ^ p * A ^ (-p)) * (M⁻¹)ᴴ := by
          rw [Matrix.mul_nonsing_inv _ hMdet, Matrix.mul_one, Matrix.mul_assoc Mᴴ]
      _ = Mᴴ * (M⁻¹)ᴴ := by rw [hAp, Matrix.mul_one]
      _ = 1 := by rw [Matrix.conjTranspose_nonsing_inv, Matrix.mul_nonsing_inv _ hMct_det]
  have hright : (1 - (B + 1)⁻¹) * (B + 1) = B := by
    rw [Matrix.sub_mul, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hB1.isUnit), add_sub_cancel_right]
  have hprod1 : (1 + C) * (1 - (B + 1)⁻¹) * (B + 1) = 1 * (B + 1) := by
    rw [Matrix.mul_assoc, hright, Matrix.add_mul, Matrix.one_mul, hCB, Matrix.one_mul]
  have hprod : (1 + C) * (1 - (B + 1)⁻¹) = 1 := hB1.isUnit.mul_right_cancel hprod1
  calc
    (1 + C)⁻¹ = (1 + C)⁻¹ * ((1 + C) * (1 - (B + 1)⁻¹)) := by rw [hprod, Matrix.mul_one]
    _ = 1 - (B + 1)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit h1C.isUnit),
          Matrix.one_mul]

private lemma concaveOn_inv_one_add_conjTranspose_rpow_of_isUnit {M : Matrix n n 𝕜}
    (hMu : IsUnit M) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ (1 + Mᴴ * A ^ p * M)⁻¹) := by
  have hnp : -p ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hrpow := concaveOn_posDef_rpow_zero_one (n := n) (𝕜 := 𝕜) hnp
  have hMinv_u : IsUnit (M⁻¹)ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose, det_nonsing_inv]
    exact (isUnit_det_of_isUnit hMu).ringInverse.star
  set B : Matrix n n 𝕜 → Matrix n n 𝕜 := fun A ↦ ((M⁻¹)ᴴ)ᴴ * A ^ (-p) * (M⁻¹)ᴴ
  have hBpd : ∀ {A : Matrix n n 𝕜}, A.PosDef → (B A + 1).PosDef := fun hA ↦
    ((hA.rpow_posDef (-p)).conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit hMinv_u)).add_posSemidef PosDef.one.posSemidef
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  dsimp only
  rw [inv_one_add_conjTranspose_rpow_eq hMu p hcomb,
    inv_one_add_conjTranspose_rpow_eq hMu p hA₁,
    inv_one_add_conjTranspose_rpow_eq hMu p hA₂]
  have hBeq : ∀ X : Matrix n n 𝕜, M⁻¹ * X ^ (-p) * (M⁻¹)ᴴ = B X := fun X ↦ by
    dsimp only [B]
    rw [conjTranspose_conjTranspose]
  rw [hBeq A₁, hBeq A₂, hBeq (a • A₁ + b • A₂)]
  have hconcA : a • A₁ ^ (-p) + b • A₂ ^ (-p) ≤ (a • A₁ + b • A₂) ^ (-p) :=
    hrpow.2 hA₁ hA₂ ha hb hab
  have hconcB : a • B A₁ + b • B A₂ ≤ B (a • A₁ + b • A₂) := by
    simpa only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using
      conjTranspose_mul_mul_mono (M⁻¹)ᴴ hconcA
  have hle1 : a • (B A₁ + 1) + b • (B A₂ + 1) ≤ B (a • A₁ + b • A₂) + 1 := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    exact add_le_add_left hconcB 1
  have hconv_pd : (a • (B A₁ + 1) + b • (B A₂ + 1)).PosDef :=
    TauCeti.convex_setOfPred_posDef (hBpd hA₁) (hBpd hA₂) ha hb hab
  have hinv_le := (hconv_pd.inv_le_inv hle1).trans
    (Matrix.convexOn_posDef_inv.2 (hBpd hA₁) (hBpd hA₂) ha hb hab)
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  exact sub_le_sub_left hinv_le 1

private lemma concaveOn_inv_one_add_conjTranspose_rpow (M : Matrix n n 𝕜) {p : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ (1 + Mᴴ * A ^ p * M)⁻¹) := by
  have hF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ (1 + (M + ε • 1)ᴴ * A ^ p * (M + ε • 1))⁻¹) :=
    (eventually_isUnit_add_smul_one M).mono fun _ hε ↦
      concaveOn_inv_one_add_conjTranspose_rpow_of_isUnit hε hp1 hp0
  refine matrix_concaveOn_of_tendsto TauCeti.convex_setOfPred_posDef hF fun A hA ↦ ?_
  have hP : (1 + Mᴴ * A ^ p * M).PosDef :=
    PosDef.one.add_posSemidef ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same M)
  have hM_lim : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝[>] 0) (𝓝 M) := by
    have h0 : Tendsto (fun ε : ℝ ↦ M + ε • (1 : Matrix n n 𝕜)) (𝓝 0) (𝓝 M) := by
      simpa using tendsto_const_nhds.add
        ((continuous_id.tendsto (0 : ℝ)).smul_const (1 : Matrix n n 𝕜))
    exact h0.mono_left nhdsWithin_le_nhds
  have hinner_lim : Tendsto
      (fun ε : ℝ ↦ 1 + (M + ε • (1 : Matrix n n 𝕜))ᴴ * A ^ p * (M + ε • 1)) (𝓝[>] 0)
      (𝓝 (1 + Mᴴ * A ^ p * M)) :=
    tendsto_const_nhds.add
      ((((continuous_id.matrix_conjTranspose.tendsto M).comp hM_lim).mul_const (A ^ p)).mul
        hM_lim)
  exact tendsto_inv_of_posDef hP hinner_lim

/-- Operator concavity of $A \mapsto (K + H^* A^p H)^s$ on the positive definite cone for positive
definite $K$, arbitrary $H$, $-1 \le p \le 0$, and $-1 \le s \le 0$. -/
theorem concaveOn_rpow_add_conjTranspose_rpow_mul {K : Matrix n n 𝕜} (hK : K.PosDef)
    (H : Matrix n n 𝕜) {p s : ℝ} (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hs1 : -1 ≤ s) (hs0 : s ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ (K + Hᴴ * A ^ p * H) ^ s) := by
  set S : Matrix n n 𝕜 := K ^ (1 / 2 : ℝ)
  set T : Matrix n n 𝕜 := K ^ (-(1 / 2 : ℝ))
  have hT : T.PosDef := hK.rpow_posDef (-(1 / 2))
  have hST : S * T = 1 := by
    dsimp only [S, T]
    rw [← CFC.rpow_add hK.isUnit, add_neg_cancel, CFC.rpow_zero K hK.posSemidef.nonneg]
  have hTS : T * S = 1 := by
    dsimp only [S, T]
    rw [← CFC.rpow_add hK.isUnit, neg_add_cancel, CFC.rpow_zero K hK.posSemidef.nonneg]
  have hSS : S * S = K := by
    dsimp only [S]
    rw [← CFC.rpow_add hK.isUnit, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      CFC.rpow_one K hK.posSemidef.nonneg]
  set M : Matrix n n 𝕜 := H * T
  have hP_pd : ∀ {A : Matrix n n 𝕜}, A.PosDef → (K + Hᴴ * A ^ p * H).PosDef := fun hA ↦
    hK.add_posSemidef ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same H)
  have hinv_eq : ∀ {A : Matrix n n 𝕜}, A.PosDef →
      (K + Hᴴ * A ^ p * H)⁻¹ = Tᴴ * (1 + Mᴴ * A ^ p * M)⁻¹ * T := by
    intro A hA
    have h1M : (1 + Mᴴ * A ^ p * M).PosDef :=
      PosDef.one.add_posSemidef ((hA.rpow_posDef p).posSemidef.conjTranspose_mul_mul_same M)
    have hfac : K + Hᴴ * A ^ p * H = S * (1 + Mᴴ * A ^ p * M) * S := by
      dsimp only [M]
      rw [conjTranspose_mul, hT.isHermitian.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        hSS]
      congr 1
      calc
        Hᴴ * A ^ p * H = (S * T) * Hᴴ * A ^ p * H * (T * S) := by
          rw [hST, hTS, Matrix.one_mul, Matrix.mul_one]
        _ = S * (T * Hᴴ * A ^ p * (H * T)) * S := by simp only [Matrix.mul_assoc]
    have hprod : (K + Hᴴ * A ^ p * H) * (Tᴴ * (1 + Mᴴ * A ^ p * M)⁻¹ * T) = 1 := by
      rw [hfac, hT.isHermitian.eq]
      calc
        (S * (1 + Mᴴ * A ^ p * M) * S) * (T * (1 + Mᴴ * A ^ p * M)⁻¹ * T)
            = S * (1 + Mᴴ * A ^ p * M) * (S * T) * (1 + Mᴴ * A ^ p * M)⁻¹ * T := by
              simp only [Matrix.mul_assoc]
        _ = S * ((1 + Mᴴ * A ^ p * M) * (1 + Mᴴ * A ^ p * M)⁻¹) * T := by
              rw [hST, Matrix.mul_one, Matrix.mul_assoc S]
        _ = S * T := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit h1M.isUnit), Matrix.mul_one]
        _ = 1 := hST
    calc
      (K + Hᴴ * A ^ p * H)⁻¹
          = (K + Hᴴ * A ^ p * H)⁻¹ *
              ((K + Hᴴ * A ^ p * H) * (Tᴴ * (1 + Mᴴ * A ^ p * M)⁻¹ * T)) := by
            rw [hprod, Matrix.mul_one]
      _ = Tᴴ * (1 + Mᴴ * A ^ p * M)⁻¹ * T := by
            rw [← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit (hP_pd hA).isUnit), Matrix.one_mul]
  have hconc_inv : ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ (K + Hᴴ * A ^ p * H)⁻¹) := by
    have h1 := concaveOn_inv_one_add_conjTranspose_rpow M hp1 hp0
    refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
    have hcomb := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
    dsimp only
    rw [hinv_eq hcomb, hinv_eq hA₁, hinv_eq hA₂]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using
      conjTranspose_mul_mul_mono T (h1.2 hA₁ hA₂ ha hb hab)
  have hns : -s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hrpow_conc := concaveOn_posDef_rpow_zero_one (n := n) (𝕜 := 𝕜) hns
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • A₁ + b • A₂).PosDef := TauCeti.convex_setOfPred_posDef hA₁ hA₂ ha hb hab
  set f : Matrix n n 𝕜 → Matrix n n 𝕜 := fun A ↦ (K + Hᴴ * A ^ p * H)⁻¹
  have hf_eq : ∀ {A : Matrix n n 𝕜}, A.PosDef →
      (K + Hᴴ * A ^ p * H) ^ s = (f A) ^ (-s) := fun hA ↦ by
    conv_lhs => rw [← neg_neg s, (hP_pd hA).rpow_neg]
  dsimp only
  rw [hf_eq hcomb, hf_eq hA₁, hf_eq hA₂]
  have hf₁ : (f A₁).PosDef := (hP_pd hA₁).inv
  have hf₂ : (f A₂).PosDef := (hP_pd hA₂).inv
  have hf_comb : (a • f A₁ + b • f A₂).PosSemidef :=
    (TauCeti.convex_setOfPred_posDef hf₁ hf₂ ha hb hab).posSemidef
  exact (hrpow_conc.2 hf₁ hf₂ ha hb hab).trans
    (hf_comb.rpow_le_rpow_of_mem_Icc_zero_one hns (hconc_inv.2 hA₁ hA₂ ha hb hab))

/-- Operator concavity of $A \mapsto (K + H^* A^p H)^s$ for positive semidefinite `K` whenever
`K + Hᴴ * A ^ p * H` is positive definite for all `A > 0` (`-1 ≤ p, s ≤ 0`). -/
theorem concaveOn_rpow_add_conjTranspose_rpow_mul_of_posSemidef {K : Matrix n n 𝕜}
    (hK : K.PosSemidef) (H : Matrix n n 𝕜) {p s : ℝ}
    (hpos : ∀ {A : Matrix n n 𝕜}, A.PosDef → (K + Hᴴ * A ^ p * H).PosDef)
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hs1 : -1 ≤ s) (hs0 : s ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ (K + Hᴴ * A ^ p * H) ^ s) := by
  have hF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ (K + ε • 1 + Hᴴ * A ^ p * H) ^ s) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact concaveOn_rpow_add_conjTranspose_rpow_mul
      (PosDef.posSemidef_add hK (PosDef.one.smul hε)) H hp1 hp0 hs1 hs0
  refine matrix_concaveOn_of_tendsto TauCeti.convex_setOfPred_posDef hF fun A hA ↦ ?_
  have hF_pd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (K + ε • (1 : Matrix n n 𝕜) + Hᴴ * A ^ p * H).PosDef := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show K + ε • (1 : Matrix n n 𝕜) + Hᴴ * A ^ p * H =
        (K + Hᴴ * A ^ p * H) + ε • 1 by abel]
    exact (hpos hA).add_posSemidef (PosDef.one.smul hε).posSemidef
  have hlim : Tendsto (fun ε : ℝ ↦ K + ε • (1 : Matrix n n 𝕜) + Hᴴ * A ^ p * H) (𝓝[>] 0)
      (𝓝 (K + Hᴴ * A ^ p * H)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ K + ε • (1 : Matrix n n 𝕜) + Hᴴ * A ^ p * H) (𝓝 0)
        (𝓝 (K + Hᴴ * A ^ p * H)) := by
      simpa using (tendsto_const_nhds.add
        ((continuous_id.tendsto (0 : ℝ)).smul_const (1 : Matrix n n 𝕜))).add_const
        (Hᴴ * A ^ p * H)
    exact h0.mono_left nhdsWithin_le_nhds
  exact tendsto_rpow_of_posDef s hF_pd (hpos hA) hlim

/-- Concavity of `psiTraceFun K H p s` on positive definite matrices for positive semidefinite `K`
whenever `K + Hᴴ * A ^ p * H` is positive definite for all `A > 0` (`-1 ≤ p, s ≤ 0`). -/
theorem concaveOn_psiTraceFun_of_neg {K : Matrix n n 𝕜} (hK : K.PosSemidef) (H : Matrix n n 𝕜)
    {p s : ℝ} (hpos : ∀ {A : Matrix n n 𝕜}, A.PosDef → (K + Hᴴ * A ^ p * H).PosDef)
    (hp1 : -1 ≤ p) (hp0 : p ≤ 0) (hs1 : -1 ≤ s) (hs0 : s ≤ 0) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (psiTraceFun K H p s) := by
  have hop := concaveOn_rpow_add_conjTranspose_rpow_mul_of_posSemidef hK H hpos hp1 hp0 hs1 hs0
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have htr := re_trace_mono (hop.2 hA₁ hA₂ ha hb hab)
  simpa only [psiTraceFun_apply, trace_add, trace_smul, map_add, RCLike.smul_re,
    smul_eq_mul] using htr

/-- Operator concavity of $A \mapsto (\exp_p(L + H^* \log_p(A) H))^q$ (without the trace) for
`0 ≤ p < 1`, Hermitian `L` with `0 ≤ (p - 1) • L`, contraction `H`, and `0 ≤ q ≤ 1 - p`. -/
theorem concaveOn_rpow_matrixDeformedExp_of_le_one_sub {L H : Matrix n n 𝕜} (hL : L.IsHermitian)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 - p) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      (fun A ↦ (matrixDeformedExp p (L + Hᴴ * matrixDeformedLog p A * H)) ^ q) := by
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hK : (1 - Hᴴ * H + (p - 1) • L).PosSemidef := h1H.add hpL
  have hpm1_neg : p - 1 < 0 := sub_neg.mpr hp1
  have hs0 : q / (p - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hq0 hpm1_neg.le
  have hs1 : -1 ≤ q / (p - 1) := by rw [le_div_iff_of_neg hpm1_neg]; linarith
  have hop := concaveOn_rpow_add_conjTranspose_rpow_mul_of_posSemidef hK H
    (fun hA ↦ posDef_one_sub_conjTranspose_mul_self_add_rpow L hpL hH hA)
    (by linarith) hpm1_neg.le hs1 hs0
  refine hop.congr fun A hA ↦ ?_
  have hdom := inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog hL hpL hH hA
  have hpos : (1 + (p - 1) • (L + Hᴴ * matrixDeformedLog p A * H)).PosDef :=
    ((inMatrixDeformedExpDomain_def p _).mp hdom).2.resolve_left hp1.ne
  have heq : 1 + (p - 1) • (L + Hᴴ * matrixDeformedLog p A * H) =
      1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H := by
    have hp_ne : p - 1 ≠ 0 := hpm1_neg.ne
    rw [matrixDeformedLog_eq_smul_rpow_sub hA hp1.ne, smul_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ hp_ne, one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    abel
  rw [matrixDeformedExp_eq_rpow hp1.ne hpos,
    CFC.rpow_rpow _ (1 / (p - 1)) q hpos.isStrictlyPositive, heq,
    show 1 / (p - 1) * q = q / (p - 1) by ring]

/-- Scalar trace concavity of `phiTraceFun L H p q` on positive definite matrices for `0 ≤ p < 1`,
Hermitian `L` with `0 ≤ (p - 1) • L`, contraction `H`, and `0 ≤ q ≤ 1 - p`. -/
theorem concaveOn_phiTraceFun_of_le_one_sub {L H : Matrix n n 𝕜} (hL : L.IsHermitian)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 - p) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (phiTraceFun L H p q) := by
  have hop := concaveOn_rpow_matrixDeformedExp_of_le_one_sub hL hp0 hp1 hpL hH hq0 hq1
  refine ⟨TauCeti.convex_setOfPred_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have htr := re_trace_mono (hop.2 hA₁ hA₂ ha hb hab)
  simpa only [phiTraceFun_apply, trace_add, trace_smul, map_add, RCLike.smul_re,
    smul_eq_mul] using htr

end OperatorConcavity

end Papers.arxiv_2307_13097
