module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06894.Defs
public import Papers.arxiv_2312_06894.PoissonDifferentiation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Papers.arxiv_2312_06894.KernelEstimates
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Higher-Order Wirtinger Derivatives of $u_{\alpha,\beta}$ and $P_{\alpha,\beta}[\varphi]$

Formalizes `Lemma` (`\cite{KO}`, `main.tex:254-259`, Case-1 disproof and repair) and Section 3
(`Lemma \ref{polinom}`, `Remark (k = l)`, `Proposition \ref{visiuab}`, `Theorem \ref{estkluab}`,
`main.tex:560-648`) under standard Lean axioms.

## Source correspondence
* `main.tex:254-259`: `koGPrinted`, `disproof_lemma_KO`, `koG`, `contDiffOn_koG`,
  `lemma_KO_repaired`.
* `main.tex:560-592`: `kernelVarU`, `kernelVarV`, `kernelVarW`, `remark_polinom_diag`,
  `lemma_polinom_over_smooth`, `lemma_polinom`.
* `main.tex:594-648`: `proposition_visiuab`, `theorem_estkluab_top`, `theorem_estkluab_one`,
  `theorem_estkluab_of_one_lt_lt_top`, `theorem_estkluab`.

## Formalization Notes
* Case-1 discrepancy in `Lemma` (`\cite{KO}`, `main.tex:258`): `\partial^{k-1} g_{k-1}` fails for
  `k \ge 3` (`disproof_lemma_KO`); replacing it by `\partial g_{k-1}` gives `koG`
  (`lemma_KO_repaired`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_06894
open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Real

section Helpers
private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ openUnitDisk) : 0 < 1 - ‖z‖ ^ 2 := by
  have := mem_openUnitDisk_iff.mp hz; nlinarith [norm_nonneg z]
private lemma one_sub_norm_sq_eq (z : ℂ) : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 1 - z * star z := by
  change _ = 1 - z * starRingEnd ℂ z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
private lemma one_sub_ne_zero {z : ℂ} (hz : z ∈ openUnitDisk) : 1 - z ≠ 0 := fun h ↦ by
  have := mem_openUnitDisk_iff.mp hz; rw [← sub_eq_zero.mp h, norm_one] at this; linarith
private lemma one_sub_star_ne_zero {z : ℂ} (hz : z ∈ openUnitDisk) : 1 - star z ≠ 0 := fun h ↦ by
  have := mem_openUnitDisk_iff.mp hz
  rw [← norm_star, ← sub_eq_zero.mp h, norm_one] at this; linarith
private lemma one_sub_norm_sq_ne_zero {z : ℂ} (hz : z ∈ openUnitDisk) :
    ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (one_sub_norm_sq_pos hz).ne'
private lemma eventuallyEq_nhds_disk {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ openUnitDisk)
    (h : ∀ w ∈ openUnitDisk, f w = g w) : f =ᶠ[𝓝 z] g :=
  Filter.eventually_of_mem (isOpen_openUnitDisk.mem_nhds hz) h
private lemma norm_mul_star_eq (z : ℂ) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) : ‖z * star ζ‖ = ‖z‖ := by
  rw [norm_mul, norm_star, mem_unitCircleSet_iff.mp hζ, mul_one]
private lemma mul_star_mem {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    z * star ζ ∈ openUnitDisk := by
  rw [mem_openUnitDisk_iff, norm_mul_star_eq z hζ]; exact mem_openUnitDisk_iff.mp hz
private lemma planarWirtingerDeriv_mul' {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : planarWirtingerDeriv (fun w ↦ f w * g w) z =
      f z * planarWirtingerDeriv g z + planarWirtingerDeriv f z * g z := by
  simpa only [planarWirtingerDeriv_apply, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply hf hg (1 : ℂ)
private lemma planarWirtingerDerivBar_mul' {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      f z * planarWirtingerDerivBar g z + planarWirtingerDerivBar f z * g z := by
  simpa only [planarWirtingerDerivBar_apply, smul_eq_mul] using
    TauCeti.conjWirtingerDeriv_smul_apply hf hg (1 : ℂ)
private lemma planarWirtingerDeriv_const_sub (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c - f w) z = -planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, fderiv_const_sub]; simp; ring
private lemma planarWirtingerDerivBar_const_sub (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ c - f w) z = -planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, fderiv_const_sub]
  simp; ring
private lemma pwd_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (f w)⁻¹) z = -planarWirtingerDeriv f z * (f z)⁻¹ ^ 2 := by
  rw [show (fun w ↦ (f w)⁻¹) = (fun u : ℂ ↦ u⁻¹) ∘ f from rfl,
    planarWirtingerDeriv_comp_of_differentiableAt_left (g := fun u : ℂ ↦ u⁻¹) (F := f)
      (hasDerivAt_inv hz).differentiableAt hf, deriv_inv, inv_pow]; ring
private lemma pwdBar_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    planarWirtingerDerivBar (fun w ↦ (f w)⁻¹) z = -planarWirtingerDerivBar f z * (f z)⁻¹ ^ 2 := by
  rw [show (fun w ↦ (f w)⁻¹) = (fun u : ℂ ↦ u⁻¹) ∘ f from rfl,
    planarWirtingerDerivBar_comp_of_differentiableAt_left (g := fun u : ℂ ↦ u⁻¹) (F := f)
      (hasDerivAt_inv hz).differentiableAt hf, deriv_inv, inv_pow]; ring
private lemma contDiffOn_inv_one_sub : ContDiffOn ℝ ⊤ (fun z : ℂ ↦ (1 - z)⁻¹) openUnitDisk :=
  (contDiff_const.sub contDiff_id).contDiffOn.inv fun _ hz ↦ one_sub_ne_zero hz
private lemma contDiffOn_inv_one_sub_star :
    ContDiffOn ℝ ⊤ (fun z : ℂ ↦ (1 - star z)⁻¹) openUnitDisk :=
  (contDiff_const.sub Complex.conjCLE.contDiff).contDiffOn.inv fun _ hz ↦ one_sub_star_ne_zero hz
private lemma contDiffOn_inv_one_sub_norm_sq :
    ContDiffOn ℝ ⊤ (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) openUnitDisk := by
  rw [show (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹) = fun z ↦ (1 - z * star z)⁻¹ from
    funext fun z ↦ by rw [one_sub_norm_sq_eq]]
  exact (contDiff_const.sub (contDiff_id.mul Complex.conjCLE.contDiff)).contDiffOn.inv fun z hz ↦
    by change 1 - z * star z ≠ 0; rw [← one_sub_norm_sq_eq]; exact one_sub_norm_sq_ne_zero hz
private lemma contDiffOn_mixedWirtingerDeriv (k l : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f openUnitDisk) :
    ContDiffOn ℝ ⊤ (mixedWirtingerDeriv k l f) openUnitDisk := by
  induction k with
  | zero => induction l with
    | zero => simpa using hf
    | succ l ih =>
      simp only [mixedWirtingerDeriv_def, Function.iterate_zero_apply, Function.iterate_succ_apply']
        at ih ⊢; exact contDiffOn_planarWirtingerDerivBar_of_isOpen ih isOpen_openUnitDisk (by simp)
  | succ k ih =>
    rw [mixedWirtingerDeriv_succ_left]
    exact contDiffOn_planarWirtingerDeriv_of_isOpen ih isOpen_openUnitDisk (by simp)
private lemma eqOn_mixedWirtingerDeriv_succ_right {f : ℂ → ℂ} (hf : ContDiffOn ℝ ⊤ f openUnitDisk)
    (k l : ℕ) : EqOn (mixedWirtingerDeriv k (l + 1) f)
      (planarWirtingerDerivBar (mixedWirtingerDeriv k l f)) openUnitDisk := by
  induction k with
  | zero => intro _ _; simp [mixedWirtingerDeriv_def, Function.iterate_succ_apply']
  | succ k ih =>
    intro z hz; rw [mixedWirtingerDeriv_succ_left, mixedWirtingerDeriv_succ_left,
      (eventuallyEq_nhds_disk hz fun _ hw ↦ ih hw).planarWirtingerDeriv]
    exact planarWirtingerDeriv_comm_planarWirtingerDerivBar (((contDiffOn_mixedWirtingerDeriv k l
      hf).contDiffAt (isOpen_openUnitDisk.mem_nhds hz)).of_le (by simp))
end Helpers

section LemmaKO
/-- Literal printed auxiliary sequence `g_k` from `Lemma` (`\cite{KO}`, `main.tex:258`),
including the erroneous `(k - 1)`-fold derivative `\partial^{k-1} g_{k-1}`. -/
def koGPrinted (α β : ℂ) : ℕ → ℂ → ℂ
  | 0 => 0
  | 1 => fun z ↦ -((α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * alphaBetaKernel α β z
  | n + 2 => fun z ↦ (ascPochhammer ℂ (n + 1)).eval (α + 1) / (1 - z) ^ (n + 1) *
      koGPrinted α β 1 z + (planarWirtingerDeriv^[n + 1] (koGPrinted α β (n + 1))) z
lemma koGPrinted_zero (α β : ℂ) : koGPrinted α β 0 = 0 := by conv_lhs => rw [koGPrinted]
lemma koGPrinted_one (α β : ℂ) : koGPrinted α β 1 = fun z ↦
    -((α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * alphaBetaKernel α β z := by
  conv_lhs => rw [koGPrinted]
lemma koGPrinted_succ_succ (α β : ℂ) (n : ℕ) : koGPrinted α β (n + 2) = fun z ↦
    (ascPochhammer ℂ (n + 1)).eval (α + 1) / (1 - z) ^ (n + 1) * koGPrinted α β 1 z +
      (planarWirtingerDeriv^[n + 1] (koGPrinted α β (n + 1))) z := by
  conv_lhs => rw [koGPrinted]

/-- Repaired auxiliary sequence `g_k` replacing `\partial^{k-1} g_{k-1}` by `\partial g_{k-1}`. -/
def koG (α β : ℂ) : ℕ → ℂ → ℂ
  | 0 => 0
  | 1 => fun z ↦ -((α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * alphaBetaKernel α β z
  | n + 2 => fun z ↦ (ascPochhammer ℂ (n + 1)).eval (α + 1) / (1 - z) ^ (n + 1) * koG α β 1 z +
      planarWirtingerDeriv (koG α β (n + 1)) z
lemma koG_zero (α β : ℂ) : koG α β 0 = 0 := by conv_lhs => rw [koG]
lemma koG_one (α β : ℂ) : koG α β 1 = fun z ↦
    -((α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * alphaBetaKernel α β z := by conv_lhs => rw [koG]
lemma koG_succ_succ (α β : ℂ) (n : ℕ) : koG α β (n + 2) = fun z ↦
    (ascPochhammer ℂ (n + 1)).eval (α + 1) / (1 - z) ^ (n + 1) * koG α β 1 z +
      planarWirtingerDeriv (koG α β (n + 1)) z := by conv_lhs => rw [koG]

private lemma pwd_inv_one_sub_star {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (fun w : ℂ ↦ (1 - star w)⁻¹) z = 0 := by
  rw [pwd_inv (f := fun w ↦ 1 - star w) ((differentiableAt_const (1 : ℂ)).sub
      Complex.conjCLE.differentiableAt) (one_sub_star_ne_zero hz), planarWirtingerDeriv_const_sub,
    show planarWirtingerDeriv (fun w : ℂ ↦ star w) z = 0 from planarWirtingerDeriv_conj z]; ring
private lemma hasDerivAt_const_mul_inv_one_sub_pow (c : ℂ) (n : ℕ) {z : ℂ}
    (hz : z ∈ openUnitDisk) : HasDerivAt (fun y : ℂ ↦ c * (1 - y)⁻¹ ^ n)
      (c * (n : ℂ) * (1 - z)⁻¹ ^ (n + 1)) z := by
  have h1 : HasDerivAt (fun y : ℂ ↦ (1 - y)⁻¹) ((1 - z)⁻¹ ^ 2) z := by
    refine (((hasDerivAt_id z).const_sub 1).inv (one_sub_ne_zero hz)).congr_deriv ?_
    rw [neg_neg, div_eq_mul_inv, one_mul, inv_pow, id_eq]
  refine ((h1.pow n).const_mul c).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m => rw [Nat.cast_succ, Nat.add_sub_cancel]; ring

/-- **Case-1 Disproof of `Lemma` (`\cite{KO}`, `main.tex:254-259`)**:
the literal printed recurrence `koGPrinted` fails at `\alpha = 0, \beta = 0, k = 3, z = 1 / 2`. -/
theorem disproof_lemma_KO :
    ∃ (α β : ℂ) (k : ℕ) (z : ℂ), IsAdmissibleParams α β ∧ 1 ≤ k ∧ z ∈ openUnitDisk ∧
      mixedWirtingerDeriv k 0 (alphaBetaKernel α β) z ≠
        (ascPochhammer ℂ k).eval (α + 1) / (1 - z) ^ k * alphaBetaKernel α β z +
          star z * koGPrinted α β k z := by
  have hz : (1 / 2 : ℂ) ∈ openUnitDisk := by rw [mem_openUnitDisk_iff]; norm_num
  have hstep {f : ℂ → ℂ} (c : ℂ) (n : ℕ) {g : ℂ → ℂ}
      (hf : ∀ w ∈ openUnitDisk, f w = c * (1 - w)⁻¹ ^ n * g w)
      (hg : ∀ w ∈ openUnitDisk, DifferentiableAt ℝ g w ∧ planarWirtingerDeriv g w = 0)
      {w : ℂ} (hw : w ∈ openUnitDisk) :
      planarWirtingerDeriv f w = c * (n : ℂ) * (1 - w)⁻¹ ^ (n + 1) * g w := by
    have hp := hasDerivAt_const_mul_inv_one_sub_pow c n hw
    rw [(eventuallyEq_nhds_disk hw hf).planarWirtingerDeriv,
      planarWirtingerDeriv_mul' (f := fun y ↦ c * (1 - y)⁻¹ ^ n) (g := g)
        (hp.differentiableAt.restrictScalars ℝ) (hg w hw).1,
      planarWirtingerDeriv_of_hasDerivAt hp, (hg w hw).2, mul_zero, zero_add]
  have hc1 : ∀ w ∈ openUnitDisk, DifferentiableAt ℝ (fun _ : ℂ ↦ (1 : ℂ)) w ∧
      planarWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w = 0 :=
    fun w _ ↦ ⟨differentiableAt_const 1, planarWirtingerDeriv_const 1 w⟩
  have hcs : ∀ w ∈ openUnitDisk, DifferentiableAt ℝ (fun y : ℂ ↦ (1 - star y)⁻¹) w ∧
      planarWirtingerDeriv (fun y : ℂ ↦ (1 - star y)⁻¹) w = 0 := fun w hw ↦
    ⟨(contDiffOn_inv_one_sub_star.contDiffAt (isOpen_openUnitDisk.mem_nhds hw)).differentiableAt
      (by simp), pwd_inv_one_sub_star hw⟩
  have hu0 : ∀ w ∈ openUnitDisk, alphaBetaKernel 0 0 w = (1 - star w)⁻¹ - 1 + (1 - w)⁻¹ :=
    fun w hw ↦ by
      rw [alphaBetaKernel_apply, zero_add, zero_add, Complex.cpow_one, Complex.cpow_one,
        Complex.cpow_one, one_sub_norm_sq_eq,
        div_eq_iff (mul_ne_zero (one_sub_ne_zero hw) (one_sub_star_ne_zero hw))]
      linear_combination (-(1 - w)) * mul_inv_cancel₀ (one_sub_star_ne_zero hw) -
        (1 - star w) * mul_inv_cancel₀ (one_sub_ne_zero hw)
  have hu1 : ∀ w ∈ openUnitDisk, planarWirtingerDeriv (alphaBetaKernel 0 0) w =
      1 * (1 - w)⁻¹ ^ 2 * 1 := fun w hw ↦ by
    have hd2 : DifferentiableAt ℝ (fun y : ℂ ↦ (1 - y)⁻¹) w :=
      (((hasDerivAt_id w).const_sub 1).inv (one_sub_ne_zero hw)).differentiableAt.restrictScalars ℝ
    rw [(eventuallyEq_nhds_disk hw hu0).planarWirtingerDeriv,
      planarWirtingerDeriv_add (f₁ := fun y ↦ (1 - star y)⁻¹ - 1) (f₂ := fun y ↦ (1 - y)⁻¹)
        ((hcs w hw).1.sub (differentiableAt_const 1)) hd2,
      planarWirtingerDeriv_sub_const, pwd_inv_one_sub_star hw, zero_add]
    simpa [pow_two] using hstep 1 1 (fun _ _ ↦ by ring) hc1 hw
  have hu2 : ∀ w ∈ openUnitDisk, planarWirtingerDeriv^[2] (alphaBetaKernel 0 0) w =
      2 * (1 - w)⁻¹ ^ 3 * 1 := fun w hw ↦ by
    have h := hstep 1 2 hu1 hc1 hw; push_cast at h ⊢; exact h.trans (by ring)
  have hg1 : ∀ w ∈ openUnitDisk, koGPrinted 0 0 1 w = (-1) * (1 - w)⁻¹ ^ 1 * (1 - star w)⁻¹ :=
    fun w hw ↦ by
      rw [koGPrinted_one]; simp only [alphaBetaKernel_apply, zero_add, Complex.cpow_one, pow_one,
        div_eq_mul_inv, mul_inv, neg_mul, one_mul]
      rw [inv_mul_cancel_left₀ (one_sub_norm_sq_ne_zero hw)]
  have hdg1 : ∀ w ∈ openUnitDisk, planarWirtingerDeriv (koGPrinted 0 0 1) w =
      (-1) * (1 - w)⁻¹ ^ 2 * (1 - star w)⁻¹ := fun w hw ↦ by simpa using hstep (-1) 1 hg1 hcs hw
  have hg2 : ∀ w ∈ openUnitDisk, koGPrinted 0 0 2 w = (-2) * (1 - w)⁻¹ ^ 2 * (1 - star w)⁻¹ :=
    fun w hw ↦ by
      rw [koGPrinted_succ_succ]; dsimp only
      rw [Function.iterate_one, hdg1 w hw, hg1 w hw, ascPochhammer_one]
      simp only [Polynomial.eval_X]; ring
  have hdg2 : ∀ w ∈ openUnitDisk, planarWirtingerDeriv (koGPrinted 0 0 2) w =
      (-4) * (1 - w)⁻¹ ^ 3 * (1 - star w)⁻¹ := fun w hw ↦ by
    have h := hstep (-2) 2 hg2 hcs hw; push_cast at h; exact h.trans (by ring)
  refine ⟨0, 0, 3, (1 / 2 : ℂ), by simpa using isAdmissibleParams_zero_real (α := 0) (by norm_num),
    by norm_num, hz, ?_⟩
  rw [mixedWirtingerDeriv_def, Function.iterate_zero_apply, Function.iterate_succ_apply',
    hstep 2 3 hu2 hc1 hz, koGPrinted_succ_succ]; dsimp only
  rw [Function.iterate_succ_apply', Function.iterate_one, hstep (-4) 3 hdg2 hcs hz,
    hg1 _ hz, hu0 _ hz, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    ascPochhammer_zero]; norm_num

/-- Smoothness of `koG \alpha \beta k` on `\mathbb{D}` for all `k \ge 1`. -/
theorem contDiffOn_koG (α β : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ⊤ (koG α β k) openUnitDisk := by
  have h1 : ContDiffOn ℝ ⊤ (koG α β 1) openUnitDisk := by
    rw [koG_one, show (fun z : ℂ ↦ -((α + β + 1) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) *
        alphaBetaKernel α β z) = fun z ↦ -(α + β + 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        alphaBetaKernel α β z from funext fun _ ↦ by ring]
    exact (contDiffOn_const.mul contDiffOn_inv_one_sub_norm_sq).mul (contDiffOn_alphaBetaKernel α β)
  cases k with | zero => omega | succ m => induction m with
    | zero => exact h1
    | succ m ihm =>
      rw [koG_succ_succ, show (fun z : ℂ ↦ (ascPochhammer ℂ (m + 1)).eval (α + 1) /
            (1 - z) ^ (m + 1) * koG α β 1 z + planarWirtingerDeriv (koG α β (m + 1)) z) =
          fun z ↦ (ascPochhammer ℂ (m + 1)).eval (α + 1) * (1 - z)⁻¹ ^ (m + 1) * koG α β 1 z +
            planarWirtingerDeriv (koG α β (m + 1)) z from
        funext fun _ ↦ by rw [div_eq_mul_inv, inv_pow]]
      exact ((contDiffOn_const.mul (contDiffOn_inv_one_sub.pow (m + 1))).mul h1).add
        (contDiffOn_planarWirtingerDeriv_of_isOpen (ihm (by omega)) isOpen_openUnitDisk (by simp))

/-- **Repaired `Lemma` (`\cite{KO}`, `main.tex:254-259`)**: for `\alpha, \beta \in \mathbb{C}`,
`k \ge 1`, `z \in \mathbb{D}`, `\partial^k u_{\alpha,\beta}(z) =
\frac{(\alpha+1)_k}{(1-z)^k} u_{\alpha,\beta}(z) + \bar z g_k(z)`. -/
theorem lemma_KO_repaired (α β : ℂ) {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ openUnitDisk) :
    mixedWirtingerDeriv k 0 (alphaBetaKernel α β) z =
      (ascPochhammer ℂ k).eval (α + 1) / (1 - z) ^ k * alphaBetaKernel α β z +
        star z * koG α β k z := by
  cases k with | zero => omega | succ m => revert z; induction m with
    | zero => intro z hz; rw [Nat.zero_add, mixedWirtingerDeriv_one_zero,
        planarWirtingerDeriv_alphaBetaKernel α β hz, koG_one]; simp; ring
    | succ m ihm =>
      intro z hz; rw [mixedWirtingerDeriv_succ_left,
        (eventuallyEq_nhds_disk hz fun _ hw ↦ ihm (by omega) hw).planarWirtingerDeriv]
      let F : ℂ → ℂ := fun w ↦ (ascPochhammer ℂ (m + 1)).eval (α + 1) * (1 - w)⁻¹ ^ (m + 1)
      have hd_f := hasDerivAt_const_mul_inv_one_sub_pow ((ascPochhammer ℂ (m + 1)).eval (α + 1))
        (m + 1) hz
      have hdu := ((contDiffOn_alphaBetaKernel α β).contDiffAt
        (isOpen_openUnitDisk.mem_nhds hz)).differentiableAt (by simp)
      have hdg := ((contDiffOn_koG α β (k := m + 1) (by omega)).contDiffAt
        (isOpen_openUnitDisk.mem_nhds hz)).differentiableAt (by simp)
      rw [show (fun w : ℂ ↦ (ascPochhammer ℂ (m + 1)).eval (α + 1) / (1 - w) ^ (m + 1) *
            alphaBetaKernel α β w + star w * koG α β (m + 1) w) =
          fun w ↦ F w * alphaBetaKernel α β w + star w * koG α β (m + 1) w from
        funext fun w ↦ by simp [F, div_eq_mul_inv, inv_pow],
        planarWirtingerDeriv_add (f₁ := fun w ↦ F w * alphaBetaKernel α β w)
          (f₂ := fun w ↦ star w * koG α β (m + 1) w)
          ((hd_f.differentiableAt.restrictScalars ℝ).mul hdu)
          (Complex.conjCLE.differentiableAt.mul hdg),
        planarWirtingerDeriv_mul' (f := F) (g := alphaBetaKernel α β)
          (hd_f.differentiableAt.restrictScalars ℝ) hdu, planarWirtingerDeriv_of_hasDerivAt hd_f,
        planarWirtingerDeriv_mul' (f := fun w : ℂ ↦ star w) (g := koG α β (m + 1))
          Complex.conjCLE.differentiableAt hdg,
        show planarWirtingerDeriv (fun w : ℂ ↦ star w) z = 0 from planarWirtingerDeriv_conj z,
        zero_mul, add_zero, planarWirtingerDeriv_alphaBetaKernel α β hz, koG_succ_succ]
      dsimp only; rw [koG_one]; dsimp only
      simp only [F, ascPochhammer_succ_eval, div_eq_mul_inv, inv_pow]
      push_cast; field_simp [one_sub_ne_zero hz]; ring
end LemmaKO

section PolynomialStructure
open MvPolynomial (X C pderiv eval monomial totalDegree)

/-- Rational kernel coordinate `U(z) = (1 - |z|^2)^{-1}`. -/
def kernelVarU (z : ℂ) : ℂ := ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹
/-- Rational kernel coordinate `V(z) = (1 - z)^{-1}`. -/
def kernelVarV (z : ℂ) : ℂ := (1 - z)⁻¹
/-- Rational kernel coordinate `W(z) = (1 - \bar z)^{-1}`. -/
def kernelVarW (z : ℂ) : ℂ := (1 - star z)⁻¹
lemma kernelVarU_def : kernelVarU = fun z ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ := by rfl
lemma kernelVarV_def : kernelVarV = fun z ↦ (1 - z)⁻¹ := by rfl
lemma kernelVarW_def : kernelVarW = fun z ↦ (1 - star z)⁻¹ := by rfl
@[simp, grind =] lemma kernelVarU_apply (z : ℂ) :
    kernelVarU z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)⁻¹ := by rfl
@[simp, grind =] lemma kernelVarV_apply (z : ℂ) : kernelVarV z = (1 - z)⁻¹ := by rfl
@[simp, grind =] lemma kernelVarW_apply (z : ℂ) : kernelVarW z = (1 - star z)⁻¹ := by rfl

/-- On `\mathbb{D}`, `\bar z W(z) = W(z) - 1`. -/
theorem star_mul_kernelVarW {z : ℂ} (hz : z ∈ openUnitDisk) :
    star z * kernelVarW z = kernelVarW z - 1 := by
  have h : (1 - star z) * kernelVarW z = 1 := by
    rw [kernelVarW_apply]; exact mul_inv_cancel₀ (one_sub_star_ne_zero hz)
  linear_combination -h
/-- On `\mathbb{D}`, `z V(z) = V(z) - 1`. -/
theorem self_mul_kernelVarV {z : ℂ} (hz : z ∈ openUnitDisk) :
    z * kernelVarV z = kernelVarV z - 1 := by
  have h : (1 - z) * kernelVarV z = 1 := by
    rw [kernelVarV_apply]; exact mul_inv_cancel₀ (one_sub_ne_zero hz)
  linear_combination -h
/-- On `\mathbb{D}`, `z \bar z U(z) = U(z) - 1`. -/
theorem mul_star_mul_kernelVarU {z : ℂ} (hz : z ∈ openUnitDisk) :
    z * star z * kernelVarU z = kernelVarU z - 1 := by
  have hr := one_sub_norm_sq_ne_zero hz; rw [one_sub_norm_sq_eq] at hr
  have h : (1 - z * star z) * kernelVarU z = 1 := by
    rw [kernelVarU_apply, one_sub_norm_sq_eq]; exact mul_inv_cancel₀ hr
  linear_combination -h
/-- On `\mathbb{D}`, `U V + U W - V W - U = 0`. -/
theorem kernelVar_relation {z : ℂ} (hz : z ∈ openUnitDisk) :
    kernelVarU z * kernelVarV z + kernelVarU z * kernelVarW z -
      kernelVarV z * kernelVarW z - kernelVarU z = 0 := by
  linear_combination (kernelVarU z * star z * kernelVarW z) * self_mul_kernelVarV hz +
    (kernelVarU z * kernelVarV z - kernelVarU z) * star_mul_kernelVarW hz -
    (kernelVarV z * kernelVarW z) * mul_star_mul_kernelVarU hz

private lemma pwd_kernelVarU {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv kernelVarU z = star z * kernelVarU z ^ 2 := by
  have hr := one_sub_norm_sq_ne_zero hz; rw [one_sub_norm_sq_eq] at hr
  have h1 : planarWirtingerDeriv (fun w : ℂ ↦ 1 - w * star w) z = -star z := by
    rw [planarWirtingerDeriv_const_sub, planarWirtingerDeriv_mul' (f := fun w : ℂ ↦ w)
        (g := fun w : ℂ ↦ star w) differentiableAt_id Complex.conjCLE.differentiableAt,
      show planarWirtingerDeriv (fun w : ℂ ↦ star w) z = 0 from planarWirtingerDeriv_conj z,
      planarWirtingerDeriv_id]; ring
  rw [kernelVarU_def]; simp_rw [one_sub_norm_sq_eq]
  rw [pwd_inv (f := fun w : ℂ ↦ 1 - w * star w) ((differentiableAt_const 1).sub
      (differentiableAt_id.mul Complex.conjCLE.differentiableAt)) hr, h1]; ring
private lemma pwdBar_kernelVarU {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar kernelVarU z = z * kernelVarU z ^ 2 := by
  have hr := one_sub_norm_sq_ne_zero hz; rw [one_sub_norm_sq_eq] at hr
  have h1 : planarWirtingerDerivBar (fun w : ℂ ↦ 1 - w * star w) z = -z := by
    rw [planarWirtingerDerivBar_const_sub, planarWirtingerDerivBar_mul' (f := fun w : ℂ ↦ w)
        (g := fun w : ℂ ↦ star w) differentiableAt_id Complex.conjCLE.differentiableAt,
      show planarWirtingerDerivBar (fun w : ℂ ↦ star w) z = 1 from planarWirtingerDerivBar_conj z,
      planarWirtingerDerivBar_id]; ring
  rw [kernelVarU_def]; simp_rw [one_sub_norm_sq_eq]
  rw [pwdBar_inv (f := fun w : ℂ ↦ 1 - w * star w) ((differentiableAt_const 1).sub
      (differentiableAt_id.mul Complex.conjCLE.differentiableAt)) hr, h1]; ring
private lemma pwd_kernelVarV {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv kernelVarV z = kernelVarV z ^ 2 :=
  planarWirtingerDeriv_of_hasDerivAt
    ((((hasDerivAt_id z).const_sub 1).inv (one_sub_ne_zero hz)).congr_deriv (by simp))
private lemma pwdBar_kernelVarV {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar kernelVarV z = 0 :=
  planarWirtingerDerivBar_of_differentiableAt
    (((hasDerivAt_id z).const_sub 1).inv (one_sub_ne_zero hz)).differentiableAt
private lemma pwd_kernelVarW {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv kernelVarW z = 0 := pwd_inv_one_sub_star hz
private lemma pwdBar_kernelVarW {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar kernelVarW z = kernelVarW z ^ 2 := by
  rw [kernelVarW_def, pwdBar_inv (f := fun w : ℂ ↦ 1 - star w) ((differentiableAt_const (1 : ℂ)).sub
      Complex.conjCLE.differentiableAt) (one_sub_star_ne_zero hz),
    planarWirtingerDerivBar_const_sub,
    show planarWirtingerDerivBar (fun w : ℂ ↦ star w) z = 1 from planarWirtingerDerivBar_conj z]
  simp
private lemma pwd_u_vars (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (alphaBetaKernel α β) z =
      (-(α + β + 1) * star z * kernelVarU z + (α + 1) * kernelVarV z) * alphaBetaKernel α β z := by
  rw [planarWirtingerDeriv_alphaBetaKernel α β hz, kernelVarU_apply, kernelVarV_apply]
  simp only [div_eq_mul_inv]; ring
private lemma pwdBar_u_vars (α β : ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (alphaBetaKernel α β) z =
      (-(α + β + 1) * z * kernelVarU z + (β + 1) * kernelVarW z) * alphaBetaKernel α β z := by
  rw [planarWirtingerDerivBar_alphaBetaKernel α β hz, kernelVarU_apply, kernelVarW_apply]
  simp only [div_eq_mul_inv]; ring

private lemma diffAt_mvPoly_eval {σ : Type*} {φ : σ → ℂ → ℂ} {z : ℂ}
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) z) (P : MvPolynomial σ ℂ) :
    DifferentiableAt ℝ (fun w ↦ eval (fun i ↦ φ i w) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact differentiableAt_const a
  | add p q hp hq => simp only [map_add]; exact hp.fun_add hq
  | mul_X p j hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.fun_mul (hφ j)
private lemma derivation_mvPoly_eval {σ : Type*} [Fintype σ]
    (D : (ℂ → ℂ) → ℂ → ℂ) (hDc : ∀ c z, D (fun _ ↦ c) z = 0)
    (hDa : ∀ f g z, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w + g w) z = D f z + D g z)
    (hDm : ∀ f g z, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w * g w) z = f z * D g z + D f z * g z)
    {φ : σ → ℂ → ℂ} {z : ℂ} (hφ : ∀ i, DifferentiableAt ℝ (φ i) z) (P : MvPolynomial σ ℂ) :
    D (fun w ↦ eval (fun i ↦ φ i w) P) z =
      ∑ i : σ, eval (fun k ↦ φ k z) (pderiv i P) * D (φ i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C _ => simp [hDc]
  | add p q hp hq =>
    simp only [map_add]; rw [hDa _ _ z (diffAt_mvPoly_eval hφ p) (diffAt_mvPoly_eval hφ q), hp, hq,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | mul_X p j hp =>
    simp only [MvPolynomial.eval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
      map_mul, add_mul, Finset.sum_add_distrib]
    rw [hDm _ _ z (diffAt_mvPoly_eval hφ p) (hφ j), hp]
    have hj : ∑ i : σ, eval (fun k ↦ φ k z) p *
        eval (fun k ↦ φ k z) (Pi.single (M := fun _ : σ ↦ MvPolynomial σ ℂ) i 1 j) * D (φ i) z =
        eval (fun k ↦ φ k z) p * D (φ j) z := by
      rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
    rw [hj, Finset.sum_mul, add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma wSum_add {σ : Type*} (w : σ → ℕ) (a b : σ →₀ ℕ) :
    (a + b).sum (fun i n ↦ w i * n) = a.sum (fun i n ↦ w i * n) + b.sum (fun i n ↦ w i * n) :=
  Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
private def wDeg {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (P : MvPolynomial σ R) : ℕ :=
  P.support.sup fun d ↦ d.sum fun i n ↦ w i * n
private lemma wDeg_add {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (P Q : MvPolynomial σ R) : wDeg w (P + Q) ≤ max (wDeg w P) (wDeg w Q) := by
  classical
  exact Finset.sup_le fun _ hd ↦ (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim
    (fun h ↦ (Finset.le_sup h : _ ≤ wDeg w P).trans (le_max_left _ _))
    (fun h ↦ (Finset.le_sup h : _ ≤ wDeg w Q).trans (le_max_right _ _))
private lemma wDeg_sub {σ R : Type*} [CommRing R] (w : σ → ℕ)
    (P Q : MvPolynomial σ R) : wDeg w (P - Q) ≤ max (wDeg w P) (wDeg w Q) := by
  classical
  have hs : (-Q).support = Q.support := Finset.ext fun _ ↦ by simp [MvPolynomial.mem_support_iff]
  rw [sub_eq_add_neg]; exact (wDeg_add w P (-Q)).trans (by simp [wDeg, hs])
private lemma wDeg_mul {σ R : Type*} [CommSemiring R] (w : σ → ℕ)
    (P Q : MvPolynomial σ R) : wDeg w (P * Q) ≤ wDeg w P + wDeg w Q := by
  classical
  refine Finset.sup_le fun d hd ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [← Finset.mem_antidiagonal.mp hab, wSum_add]
  exact Nat.add_le_add
    (Finset.le_sup (MvPolynomial.mem_support_iff.mpr fun h ↦ by simp [h] at hne) : _ ≤ wDeg w P)
    (Finset.le_sup (MvPolynomial.mem_support_iff.mpr fun h ↦ by simp [h] at hne) : _ ≤ wDeg w Q)
private lemma wDeg_C {σ R : Type*} [CommSemiring R] (w : σ → ℕ) (c : R) :
    wDeg w (C c) = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
    split_ifs at hd with h; · simp [← h]
    · exact absurd rfl hd
private lemma wDeg_X {σ : Type*} (w : σ → ℕ) (i : σ) :
    wDeg w (X (R := ℂ) i) ≤ w i := by
  classical
  exact Finset.sup_le fun d hd ↦ by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
    split_ifs at hd with h; · rw [← h, Finsupp.sum_single_index (mul_zero _), mul_one]
    · exact absurd rfl hd
private lemma wDeg_C_mul {σ : Type*} (w : σ → ℕ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    wDeg w (C c * P) ≤ wDeg w P := (wDeg_mul w _ _).trans (by rw [wDeg_C, zero_add])
private lemma wDeg_X_sq {σ : Type*} (w : σ → ℕ) (i : σ) :
    wDeg w (X (R := ℂ) i ^ 2) ≤ 2 * w i := by
  rw [sq]; exact (wDeg_mul w _ _).trans (by have := wDeg_X w i; omega)
private lemma wDeg_mul_pderiv_le {σ : Type*} (w : σ → ℕ)
    (M P : MvPolynomial σ ℂ) (i : σ) :
    wDeg w (M * pderiv i P) ≤ wDeg w P + wDeg w M - w i := by
  classical
  have hsupp : ∀ m ∈ (pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := fun m hm ↦
    MvPolynomial.mem_support_iff.mpr fun h0 ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hm; exact hm rfl
  have h1 : (Finsupp.single i 1).sum (fun j n ↦ w j * n) = w i := by
    rw [Finsupp.sum_single_index (mul_zero _), mul_one]
  by_cases hp0 : pderiv i P = 0; · simp [hp0, wDeg]
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp0
    have hwi : w i ≤ wDeg w P := by
      have hle : (m₀ + Finsupp.single i 1).sum (fun j n ↦ w j * n) ≤ wDeg w P :=
        (Finset.le_sup (hsupp m₀ hm₀) : _ ≤ wDeg w P)
      rw [wSum_add, h1] at hle; omega
    have hp : wDeg w (pderiv i P) ≤ wDeg w P - w i := Finset.sup_le fun m hm ↦ by
      have hle : (m + Finsupp.single i 1).sum (fun j n ↦ w j * n) ≤ wDeg w P :=
        (Finset.le_sup (hsupp m hm) : _ ≤ wDeg w P)
      rw [wSum_add, h1] at hle; omega
    exact (wDeg_mul w M _).trans (by omega)
private lemma wDeg_one_eq_totalDegree {σ R : Type*} [CommSemiring R] (P : MvPolynomial σ R) :
    wDeg (fun _ ↦ 1) P = P.totalDegree := by simp only [wDeg, one_mul, MvPolynomial.totalDegree]
private def w5 (i : Fin 5) : ℕ := if i.1 < 3 then 1 else 0
private def uvwDeg (d : Fin 5 →₀ ℕ) : ℕ := d 0 + d 1 + d 2
private lemma wSum_w5 (d : Fin 5 →₀ ℕ) : d.sum (fun i n ↦ w5 i * n) = uvwDeg d := by
  rw [Finsupp.sum_fintype d _ fun _ ↦ mul_zero _, Fin.sum_univ_five]; simp [w5, uvwDeg]
private lemma wDeg_w5 (P : MvPolynomial (Fin 5) ℂ) : wDeg w5 P = P.support.sup uvwDeg := by
  simp only [wDeg, wSum_w5]
private lemma monomial_sup_le {σ R : Type*} [CommSemiring R] (deg : (σ →₀ ℕ) → ℕ)
    (m : σ →₀ ℕ) (c : R) : (monomial m c).support.sup deg ≤ deg m :=
  Finset.sup_le fun _ hd ↦ by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
private lemma lift_wDeg_eq {σ R : Type*} [CommSemiring R]
    (deg : (σ →₀ ℕ) → ℕ) (P H : MvPolynomial σ R) (m : σ →₀ ℕ) (d : ℕ)
    (hP : P.support.sup deg ≤ d) (hH : H.support.sup deg ≤ d) (hm_deg : deg m = d)
    (hm_P : P.coeff m = 0) (hm_H : H.coeff m ≠ 0) : (P + H).support.sup deg = d := by
  classical
  refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (hm_deg ▸ Finset.le_sup
    (MvPolynomial.mem_support_iff.mpr <| by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hm_P, zero_add]; exact hm_H))
  rcases Finset.mem_union.mp (MvPolynomial.support_add hk) with h | h
  · exact (Finset.le_sup h : deg k ≤ P.support.sup deg).trans hP
  · exact (Finset.le_sup h : deg k ≤ H.support.sup deg).trans hH

private lemma fin3_sum (m : Fin 3 →₀ ℕ) : m.sum (fun _ e ↦ e) = m 0 + m 1 + m 2 := by
  rw [Finsupp.sum_fintype m (fun _ e ↦ e) fun _ ↦ rfl, Fin.sum_univ_three]
private def coord3 : Fin 3 → ℂ → ℂ | 0 => kernelVarU | 1 => kernelVarV | 2 => kernelVarW
private lemma diffAt_coord3 {z : ℂ} (hz : z ∈ openUnitDisk) (i : Fin 3) :
    DifferentiableAt ℝ (coord3 i) z := by
  have hmem := isOpen_openUnitDisk.mem_nhds hz; fin_cases i
  · exact (contDiffOn_inv_one_sub_norm_sq.contDiffAt hmem).differentiableAt (by simp)
  · exact (contDiffOn_inv_one_sub.contDiffAt hmem).differentiableAt (by simp)
  · exact (contDiffOn_inv_one_sub_star.contDiffAt hmem).differentiableAt (by simp)
private lemma deriv_eval3 (P : MvPolynomial (Fin 3) ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDeriv (fun w ↦ eval (fun i ↦ coord3 i w) P) z =
      star z * eval (fun i ↦ coord3 i z) (X 0 ^ 2 * pderiv 0 P) +
        eval (fun i ↦ coord3 i z) (X 1 ^ 2 * pderiv 1 P) := by
  rw [derivation_mvPoly_eval _ planarWirtingerDeriv_const (fun _ _ _ ↦ planarWirtingerDeriv_add)
      (fun _ _ _ ↦ planarWirtingerDeriv_mul') (diffAt_coord3 hz) P, Fin.sum_univ_three]
  simp only [coord3, pwd_kernelVarU hz, pwd_kernelVarV hz, pwd_kernelVarW hz, mul_zero, add_zero,
    map_mul, map_pow, MvPolynomial.eval_X]; ring
private lemma derivBar_eval3 (P : MvPolynomial (Fin 3) ℂ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    planarWirtingerDerivBar (fun w ↦ eval (fun i ↦ coord3 i w) P) z =
      z * eval (fun i ↦ coord3 i z) (X 0 ^ 2 * pderiv 0 P) +
        eval (fun i ↦ coord3 i z) (X 2 ^ 2 * pderiv 2 P) := by
  rw [derivation_mvPoly_eval _ planarWirtingerDerivBar_const
      (fun _ _ _ ↦ planarWirtingerDerivBar_add) (fun _ _ _ ↦ planarWirtingerDerivBar_mul')
      (diffAt_coord3 hz) P, Fin.sum_univ_three]
  simp only [coord3, pwdBar_kernelVarU hz, pwdBar_kernelVarV hz, pwdBar_kernelVarW hz, mul_zero,
    add_zero, map_mul, map_pow, MvPolynomial.eval_X]; ring

private lemma diag_step_scalar {α β z u A B₀ p0A p1A p0B0 p1B U V W : ℂ}
    (hUV : z * star z * U = U - 1) (hV : z * V = V - 1) (hW : star z * W = W - 1) :
    (A + z * (p0A * (star z * U ^ 2) + p1A * V ^ 2) + (W * p0B0 * (star z * U ^ 2) + p1B * V ^ 2) +
      (z * A + W * B₀) * (-(α + β + 1) * star z * U + (α + 1) * V)) * u =
    (A + (U - 1) * U * p0A + (V - 1) * V * p1A + V ^ 2 * p1B + (W - 1) * U ^ 2 * p0B0 -
      (α + β + 1) * (U - 1) * A + (α + 1) * (V - 1) * A -
      (α + β + 1) * (W - 1) * U * B₀ + (α + 1) * V * (W * B₀)) * u := by
  linear_combination (u * U * p0A) * hUV + (u * V * p1A) * hV + (u * U ^ 2 * p0B0) * hW -
    ((α + β + 1) * u * A) * hUV + ((α + 1) * u * A) * hV - ((α + β + 1) * U * u * B₀) * hW
private lemma diag_step (α β : ℂ) {k : ℕ} (Q : MvPolynomial (Fin 3) ℂ)
    (hQ_deg : Q.totalDegree ≤ 2 * k)
    (hQ_eq : ∀ z ∈ openUnitDisk, mixedWirtingerDeriv k k (alphaBetaKernel α β) z =
      eval ![kernelVarU z, kernelVarV z, kernelVarW z] Q * alphaBetaKernel α β z) :
    ∃ R : MvPolynomial (Fin 3) ℂ, R.totalDegree ≤ 2 * (k + 1) ∧ ∀ z ∈ openUnitDisk,
      mixedWirtingerDeriv (k + 1) (k + 1) (alphaBetaKernel α β) z =
        eval ![kernelVarU z, kernelVarV z, kernelVarW z] R * alphaBetaKernel α β z := by
  let w1 : Fin 3 → ℕ := fun _ ↦ 1
  let A := X 0 ^ 2 * pderiv 0 Q - C (α + β + 1) * X 0 * Q
  let B₀ := X 2 * pderiv 2 Q + C (β + 1) * Q; let B := X 2 * B₀
  let R := A + (X 0 - 1) * X 0 * pderiv 0 A + (X 1 - 1) * X 1 * pderiv 1 A +
    X 1 ^ 2 * pderiv 1 B + (X 2 - 1) * X 0 ^ 2 * pderiv 0 B₀ -
    C (α + β + 1) * (X 0 - 1) * A + C (α + 1) * (X 1 - 1) * A -
    C (α + β + 1) * (X 2 - 1) * X 0 * B₀ + C (α + 1) * X 1 * B
  have hX (i : Fin 3) : wDeg w1 (X (R := ℂ) i) ≤ 1 := wDeg_X w1 i
  have hXsq (i : Fin 3) : wDeg w1 (X (R := ℂ) i ^ 2) ≤ 2 := wDeg_X_sq w1 i
  have hXm1 (i : Fin 3) : wDeg w1 (X (R := ℂ) i - 1) ≤ 1 :=
    (wDeg_sub w1 _ _).trans (max_le (hX i) (by rw [← MvPolynomial.C_1, wDeg_C]; omega))
  have hm {M P : MvPolynomial (Fin 3) ℂ} {a b : ℕ} (ha : wDeg w1 M ≤ a) (hb : wDeg w1 P ≤ b) :
      wDeg w1 (M * P) ≤ a + b := (wDeg_mul w1 M P).trans (add_le_add ha hb)
  have hmp {M P : MvPolynomial (Fin 3) ℂ} (i : Fin 3) {a b : ℕ} (ha : wDeg w1 M ≤ a)
      (hb : wDeg w1 P ≤ b) : wDeg w1 (M * pderiv i P) ≤ b + a - 1 :=
    (wDeg_mul_pderiv_le w1 M P i).trans (by dsimp [w1] at *; omega)
  have hQd : wDeg w1 Q ≤ 2 * k := (wDeg_one_eq_totalDegree Q).trans_le hQ_deg
  have hA : wDeg w1 A ≤ 2 * k + 1 := (wDeg_sub w1 _ _).trans (max_le
    ((hmp 0 (hXsq 0) hQd).trans (by omega))
    ((hm ((wDeg_C_mul w1 _ _).trans (hX 0)) hQd).trans (by omega)))
  have hB₀ : wDeg w1 B₀ ≤ 2 * k := (wDeg_add w1 _ _).trans (max_le
    ((hmp 2 (hX 2) hQd).trans (by omega)) ((wDeg_C_mul w1 _ Q).trans hQd))
  have hB : wDeg w1 B ≤ 2 * k + 1 := (hm (hX 2) hB₀).trans (by omega)
  have hadd {P₁ P₂ : MvPolynomial (Fin 3) ℂ} (h1 : wDeg w1 P₁ ≤ 2 * (k + 1))
      (h2 : wDeg w1 P₂ ≤ 2 * (k + 1)) : wDeg w1 (P₁ + P₂) ≤ 2 * (k + 1) :=
    (wDeg_add w1 P₁ P₂).trans (max_le h1 h2)
  have hsub {P₁ P₂ : MvPolynomial (Fin 3) ℂ} (h1 : wDeg w1 P₁ ≤ 2 * (k + 1))
      (h2 : wDeg w1 P₂ ≤ 2 * (k + 1)) : wDeg w1 (P₁ - P₂) ≤ 2 * (k + 1) :=
    (wDeg_sub w1 P₁ P₂).trans (max_le h1 h2)
  have hR_deg : R.totalDegree ≤ 2 * (k + 1) := by
    rw [← wDeg_one_eq_totalDegree]; change wDeg w1 R ≤ 2 * (k + 1); dsimp only [R]
    refine hadd (hsub (hadd (hsub (hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact hA.trans (by omega)
    · exact (hmp 0 (hm (hXm1 0) (hX 0)) hA).trans (by omega)
    · exact (hmp 1 (hm (hXm1 1) (hX 1)) hA).trans (by omega)
    · exact (hmp 1 (hXsq 1) hB).trans (by omega)
    · exact (hmp 0 (hm (hXm1 2) (hXsq 0)) hB₀).trans (by omega)
    · exact (hm ((wDeg_C_mul w1 _ _).trans (hXm1 0)) hA).trans (by omega)
    · exact (hm ((wDeg_C_mul w1 _ _).trans (hXm1 1)) hA).trans (by omega)
    · exact (hm (hm ((wDeg_C_mul w1 _ _).trans (hXm1 2)) (hX 0)) hB₀).trans (by omega)
    · exact (hm ((wDeg_C_mul w1 _ _).trans (hX 1)) hB).trans (by omega)
  refine ⟨R, hR_deg, fun z hz ↦ ?_⟩
  have hc_ev : ∀ w, (fun i : Fin 3 ↦ coord3 i w) = ![kernelVarU w, kernelVarV w, kernelVarW w] :=
    fun _ ↦ by ext i; fin_cases i <;> rfl
  have hu_cd := contDiffOn_alphaBetaKernel α β
  have hbar : ∀ w ∈ openUnitDisk,
      planarWirtingerDerivBar (mixedWirtingerDeriv k k (alphaBetaKernel α β)) w =
        (w * eval (fun i ↦ coord3 i w) A + eval (fun i ↦ coord3 i w) B) *
          alphaBetaKernel α β w := fun w hw ↦ by
    rw [(eventuallyEq_nhds_disk hw
          fun y hy ↦ by rw [hQ_eq y hy, ← hc_ev y]).planarWirtingerDerivBar,
      planarWirtingerDerivBar_mul' (diffAt_mvPoly_eval (diffAt_coord3 hw) Q)
        ((hu_cd.contDiffAt (isOpen_openUnitDisk.mem_nhds hw)).differentiableAt (by simp)),
      derivBar_eval3 Q hw, pwdBar_u_vars α β hw]
    simp only [A, B, B₀, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, show coord3 0 = kernelVarU from rfl,
      show coord3 2 = kernelVarW from rfl]; ring
  have hdA := diffAt_mvPoly_eval (diffAt_coord3 hz) A
  have hdB := diffAt_mvPoly_eval (diffAt_coord3 hz) B
  have hdu := ((hu_cd.contDiffAt (isOpen_openUnitDisk.mem_nhds hz)).differentiableAt
    (by simp) : DifferentiableAt ℝ (alphaBetaKernel α β) z)
  rw [mixedWirtingerDeriv_succ_left, (eventuallyEq_nhds_disk hz fun _ hw ↦
      eqOn_mixedWirtingerDeriv_succ_right hu_cd k k hw).planarWirtingerDeriv,
    (eventuallyEq_nhds_disk hz hbar).planarWirtingerDeriv,
    planarWirtingerDeriv_mul' (f := fun y ↦ y * eval (fun i ↦ coord3 i y) A +
      eval (fun i ↦ coord3 i y) B) (g := alphaBetaKernel α β)
      ((differentiableAt_id.mul hdA).add hdB) hdu,
    planarWirtingerDeriv_add (f₁ := fun y ↦ y * eval (fun i ↦ coord3 i y) A)
      (f₂ := fun y ↦ eval (fun i ↦ coord3 i y) B) (differentiableAt_id.mul hdA) hdB,
    planarWirtingerDeriv_mul' (f := fun y : ℂ ↦ y) (g := fun y ↦ eval (fun i ↦ coord3 i y) A)
      differentiableAt_id hdA, planarWirtingerDeriv_id, one_mul,
    deriv_eval3 A hz, deriv_eval3 B hz, pwd_u_vars α β hz]
  have hp0B : eval (fun i ↦ coord3 i z) (pderiv 0 B) =
      kernelVarW z * eval (fun i ↦ coord3 i z) (pderiv 0 B₀) := by
    simp [B, show coord3 2 = kernelVarW from rfl,
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hB_ev : eval (fun i ↦ coord3 i z) B = kernelVarW z * eval (fun i ↦ coord3 i z) B₀ := by
    simp [B, show coord3 2 = kernelVarW from rfl]
  have hsc := diag_step_scalar (α := α) (β := β) (u := alphaBetaKernel α β z)
    (A := eval (fun i ↦ coord3 i z) A) (B₀ := eval (fun i ↦ coord3 i z) B₀)
    (p0A := eval (fun i ↦ coord3 i z) (pderiv 0 A)) (p1A := eval (fun i ↦ coord3 i z) (pderiv 1 A))
    (p0B0 := eval (fun i ↦ coord3 i z) (pderiv 0 B₀))
    (p1B := eval (fun i ↦ coord3 i z) (pderiv 1 B))
    (mul_star_mul_kernelVarU hz) (self_mul_kernelVarV hz) (star_mul_kernelVarW hz)
  simp only [map_mul, map_pow, MvPolynomial.eval_X, show coord3 0 = kernelVarU from rfl,
    show coord3 1 = kernelVarV from rfl]
  rw [hp0B, hB_ev, ← hc_ev z]; refine Eq.trans (by ring) (hsc.trans ?_)
  simp only [R, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_one, show coord3 0 = kernelVarU from rfl, show coord3 1 = kernelVarV from rfl,
    show coord3 2 = kernelVarW from rfl, ← hB_ev]

/-- **Remark (`k = l`, `main.tex:590-592`)**: `\partial^k \overline{\partial}^k u_{\alpha,\beta}`
is a constant-coefficient polynomial in `U, V, W` times `u_{\alpha,\beta}` of exact total degree
`2k`. -/
theorem remark_polinom_diag (α β : ℂ) (k : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℂ, P.totalDegree = 2 * k ∧ ∀ z ∈ openUnitDisk,
      mixedWirtingerDeriv k k (alphaBetaKernel α β) z =
        eval ![kernelVarU z, kernelVarV z, kernelVarW z] P * alphaBetaKernel α β z := by
  have hle : ∃ P : MvPolynomial (Fin 3) ℂ, P.totalDegree ≤ 2 * k ∧ ∀ z ∈ openUnitDisk,
      mixedWirtingerDeriv k k (alphaBetaKernel α β) z =
        eval ![kernelVarU z, kernelVarV z, kernelVarW z] P * alphaBetaKernel α β z := by
    induction k with | zero => exact ⟨1, by simp, fun _ _ ↦ by simp⟩ | succ k ihk =>
      obtain ⟨Q, hQd, hQe⟩ := ihk; exact diag_step α β Q hQd hQe
  obtain ⟨P, hdeg, heq⟩ := hle
  by_cases hk : k = 0; · subst hk; exact ⟨P, by omega, heq⟩
  by_cases hfull : P.totalDegree = 2 * k; · exact ⟨P, hfull, heq⟩
  let a := 2 * k - 2
  let m₀ : Fin 3 →₀ ℕ := Finsupp.single 0 (a + 1) + Finsupp.single 1 1
  let m₁ : Fin 3 →₀ ℕ := Finsupp.single 0 (a + 1) + Finsupp.single 2 1
  let m₂ : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 1 + Finsupp.single 2 1
  let m₃ : Fin 3 →₀ ℕ := Finsupp.single 0 (a + 1)
  let H : MvPolynomial (Fin 3) ℂ := monomial m₀ 1 + monomial m₁ 1 - monomial m₂ 1 - monomial m₃ 1
  have hH_deg : H.totalDegree ≤ 2 * k := by
    rw [← wDeg_one_eq_totalDegree]
    refine (wDeg_sub _ _ _).trans (max_le ((wDeg_sub _ _ _).trans (max_le ((wDeg_add _ _ _).trans
      (max_le ?_ ?_)) ?_)) ?_) <;> rw [wDeg_one_eq_totalDegree] <;>
      refine (monomial_sup_le _ _ _).trans ?_ <;> rw [fin3_sum] <;>
      simp [m₀, m₁, m₂, m₃, a] <;> omega
  have hm0_H : H.coeff m₀ = 1 := by
    have h1 : m₁ ≠ m₀ := fun h ↦ by have := congr_arg (· 1) h; simp [m₀, m₁] at this
    have h2 : m₂ ≠ m₀ := fun h ↦ by have := congr_arg (· 2) h; simp [m₀, m₂] at this
    have h3 : m₃ ≠ m₀ := fun h ↦ by have := congr_arg (· 1) h; simp [m₀, m₃] at this
    simp [H, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      MvPolynomial.coeff_monomial, h1, h2, h3]
  have hm0_P : P.coeff m₀ = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt <| by
    change _ < m₀.sum (fun _ e ↦ e); rw [fin3_sum]; simp [m₀, a]; omega
  refine ⟨P + H, lift_wDeg_eq (fun m ↦ m.sum fun _ e ↦ e) P H m₀ (2 * k) hdeg hH_deg
    (by rw [fin3_sum]; simp [m₀, a]; omega) hm0_P (by rw [hm0_H]; exact one_ne_zero), fun z hz ↦ ?_⟩
  have hm (m : Fin 3 →₀ ℕ) : eval ![kernelVarU z, kernelVarV z, kernelVarW z] (monomial m 1) =
      kernelVarU z ^ m 0 * kernelVarV z ^ m 1 * kernelVarW z ^ m 2 := by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]; rfl
  have hH0 : eval ![kernelVarU z, kernelVarV z, kernelVarW z] H = 0 := by
    simp only [H, map_sub, map_add, hm, m₀, m₁, m₂, m₃, Finsupp.add_apply, Finsupp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, mul_one,
      pow_succ]
    linear_combination (kernelVarU z ^ a) * kernelVar_relation hz
  rw [heq z hz, map_add, hH0, add_zero]

private def coord5 : Fin 5 → ℂ → ℂ
  | 0 => kernelVarU | 1 => kernelVarV | 2 => kernelVarW | 3 => id | 4 => star
private lemma fin5_step {α β : ℂ} (D : (ℂ → ℂ) → ℂ → ℂ) (hDc : ∀ c z, D (fun _ ↦ c) z = 0)
    (hDa : ∀ f g z, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w + g w) z = D f z + D g z)
    (hDm : ∀ f g z, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      D (fun w ↦ f w * g w) z = f z * D g z + D f z * g z)
    (Dφ : Fin 5 → MvPolynomial (Fin 5) ℂ) (Du P : MvPolynomial (Fin 5) ℂ)
    (hDφ_deg : ∀ i : Fin 5, wDeg w5 (Dφ i) ≤ 2 * w5 i) (hDu_deg : wDeg w5 Du ≤ 1)
    (hDφ_eq : ∀ z ∈ openUnitDisk, ∀ i : Fin 5, D (coord5 i) z = eval (fun k ↦ coord5 k z) (Dφ i))
    (hDu_eq : ∀ z ∈ openUnitDisk, D (alphaBetaKernel α β) z =
      eval (fun k ↦ coord5 k z) Du * alphaBetaKernel α β z) :
    ∃ Q : MvPolynomial (Fin 5) ℂ, wDeg w5 Q ≤ wDeg w5 P + 1 ∧ ∀ z ∈ openUnitDisk,
      D (fun w ↦ eval (fun k ↦ coord5 k w) P * alphaBetaKernel α β w) z =
        eval (fun k ↦ coord5 k z) Q * alphaBetaKernel α β z := by
  let Q := (∑ i : Fin 5, Dφ i * pderiv i P) + Du * P
  have hsum : wDeg w5 (∑ i : Fin 5, Dφ i * pderiv i P) ≤ wDeg w5 P + 1 := by
    classical
    have hmem : ∀ s : Finset (Fin 5),
        wDeg w5 (∑ i ∈ s, Dφ i * pderiv i P) ≤ wDeg w5 P + 1 := fun s ↦ by
      induction s using Finset.induction_on with | empty => simp [wDeg] | insert a s ha ih =>
        rw [Finset.sum_insert ha]; refine (wDeg_add w5 _ _).trans (max_le ?_ ih)
        have h := wDeg_mul_pderiv_le w5 (Dφ a) P a; have ha' := hDφ_deg a
        have hwa : w5 a = 0 ∨ w5 a = 1 := by fin_cases a <;> simp [w5]
        rcases hwa with _ | _ <;> omega
    exact hmem Finset.univ
  refine ⟨Q, (wDeg_add w5 _ _).trans (max_le hsum ((wDeg_mul w5 Du P).trans (by omega))),
    fun z hz ↦ ?_⟩
  have hφ_df : ∀ i : Fin 5, DifferentiableAt ℝ (coord5 i) z := fun i ↦ by
    fin_cases i; exacts [diffAt_coord3 hz 0, diffAt_coord3 hz 1, diffAt_coord3 hz 2,
      differentiableAt_id, Complex.conjCLE.differentiableAt]
  have hdu := ((contDiffOn_alphaBetaKernel α β).contDiffAt
    (isOpen_openUnitDisk.mem_nhds hz)).differentiableAt (by simp)
  rw [hDm _ _ z (diffAt_mvPoly_eval hφ_df P) hdu, hDu_eq z hz,
    derivation_mvPoly_eval D hDc hDa hDm hφ_df P]
  simp_rw [hDφ_eq z hz]; simp only [Q, map_add, map_sum, map_mul]
  generalize eval (fun k ↦ coord5 k z) P = p; generalize eval (fun k ↦ coord5 k z) Du = d
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ (eval _ (Dφ i))]; ring

private lemma polinom_fin5 (α β : ℂ) (k l : ℕ) :
    ∃ P : MvPolynomial (Fin 5) ℂ, P.support.sup uvwDeg = k + l ∧ ∀ z ∈ openUnitDisk,
      mixedWirtingerDeriv k l (alphaBetaKernel α β) z =
        eval ![kernelVarU z, kernelVarV z, kernelVarW z, z, star z] P *
          alphaBetaKernel α β z := by
  have hc_ev : ∀ w, (fun i : Fin 5 ↦ coord5 i w) =
      ![kernelVarU w, kernelVarV w, kernelVarW w, w, star w] := fun _ ↦ by
    ext i; fin_cases i <;> rfl
  have hu_cd := contDiffOn_alphaBetaKernel α β
  have hX3 : wDeg w5 (X (R := ℂ) 3) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [w5] using wDeg_X w5 3)
  have hX4 : wDeg w5 (X (R := ℂ) 4) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [w5] using wDeg_X w5 4)
  have hX1 (i : Fin 5) : wDeg w5 (X (R := ℂ) i) ≤ 1 :=
    (wDeg_X w5 i).trans (by fin_cases i <;> simp [w5])
  have hCX2 (c : ℂ) {a : Fin 5} (b : Fin 5) (ha : wDeg w5 (X (R := ℂ) a) = 0) :
      wDeg w5 (C c * X a * X b) ≤ 1 :=
    (wDeg_mul w5 _ _).trans (Nat.add_le_add ((wDeg_mul w5 _ _).trans (by rw [wDeg_C, ha])) (hX1 b))
  have step_z : ∀ (j m : ℕ) (P : MvPolynomial (Fin 5) ℂ),
      (∀ z ∈ openUnitDisk, mixedWirtingerDeriv j m (alphaBetaKernel α β) z =
        eval (fun i ↦ coord5 i z) P * alphaBetaKernel α β z) →
      ∃ Q : MvPolynomial (Fin 5) ℂ, wDeg w5 Q ≤ wDeg w5 P + 1 ∧ ∀ z ∈ openUnitDisk,
        mixedWirtingerDeriv (j + 1) m (alphaBetaKernel α β) z =
          eval (fun i ↦ coord5 i z) Q * alphaBetaKernel α β z := fun j m P hP ↦ by
    let Dφ : Fin 5 → MvPolynomial (Fin 5) ℂ := ![X 4 * X 0 ^ 2, X 1 ^ 2, 0, 1, 0]
    obtain ⟨Q, hQd, hQe⟩ := fin5_step planarWirtingerDeriv planarWirtingerDeriv_const
      (fun _ _ _ ↦ planarWirtingerDeriv_add) (fun _ _ _ ↦ planarWirtingerDeriv_mul') Dφ
      (C (-(α + β + 1)) * X 4 * X 0 + C (α + 1) * X 1) P
      (fun i ↦ by
        fin_cases i
        · exact (wDeg_mul w5 _ _).trans (by rw [hX4, zero_add]; exact wDeg_X_sq w5 0)
        · exact wDeg_X_sq w5 1
        · simp [Dφ, wDeg]
        · dsimp [Dφ]; rw [← MvPolynomial.C_1, wDeg_C]; exact Nat.zero_le _
        · simp [Dφ, wDeg])
      ((wDeg_add w5 _ _).trans (max_le (hCX2 _ 0 hX4) ((wDeg_C_mul w5 _ _).trans (hX1 1))))
      (fun z hz i ↦ by
        fin_cases i <;> simp [Dφ, coord5, pwd_kernelVarU hz, pwd_kernelVarV hz, pwd_kernelVarW hz])
      (fun z hz ↦ by rw [pwd_u_vars α β hz]; dsimp [coord5]; simp)
    exact ⟨Q, hQd, fun z hz ↦ by
      rw [mixedWirtingerDeriv_succ_left, (eventuallyEq_nhds_disk hz hP).planarWirtingerDeriv]
      exact hQe z hz⟩
  have step_zbar : ∀ (j m : ℕ) (P : MvPolynomial (Fin 5) ℂ),
      (∀ z ∈ openUnitDisk, mixedWirtingerDeriv j m (alphaBetaKernel α β) z =
        eval (fun i ↦ coord5 i z) P * alphaBetaKernel α β z) →
      ∃ Q : MvPolynomial (Fin 5) ℂ, wDeg w5 Q ≤ wDeg w5 P + 1 ∧ ∀ z ∈ openUnitDisk,
        mixedWirtingerDeriv j (m + 1) (alphaBetaKernel α β) z =
          eval (fun i ↦ coord5 i z) Q * alphaBetaKernel α β z := fun j m P hP ↦ by
    let Dφ : Fin 5 → MvPolynomial (Fin 5) ℂ := ![X 3 * X 0 ^ 2, 0, X 2 ^ 2, 0, 1]
    obtain ⟨Q, hQd, hQe⟩ := fin5_step planarWirtingerDerivBar planarWirtingerDerivBar_const
      (fun _ _ _ ↦ planarWirtingerDerivBar_add) (fun _ _ _ ↦ planarWirtingerDerivBar_mul') Dφ
      (C (-(α + β + 1)) * X 3 * X 0 + C (β + 1) * X 2) P
      (fun i ↦ by
        fin_cases i
        · exact (wDeg_mul w5 _ _).trans (by rw [hX3, zero_add]; exact wDeg_X_sq w5 0)
        · simp [Dφ, wDeg]
        · exact wDeg_X_sq w5 2
        · simp [Dφ, wDeg]
        · dsimp [Dφ]; rw [← MvPolynomial.C_1, wDeg_C]; exact Nat.zero_le _)
      ((wDeg_add w5 _ _).trans (max_le (hCX2 _ 0 hX3) ((wDeg_C_mul w5 _ _).trans (hX1 2))))
      (fun z hz i ↦ by fin_cases i <;>
        simp [Dφ, coord5, pwdBar_kernelVarU hz, pwdBar_kernelVarV hz, pwdBar_kernelVarW hz])
      (fun z hz ↦ by rw [pwdBar_u_vars α β hz]; dsimp [coord5]; simp)
    exact ⟨Q, hQd, fun z hz ↦ by
      rw [eqOn_mixedWirtingerDeriv_succ_right hu_cd j m hz,
        (eventuallyEq_nhds_disk hz hP).planarWirtingerDerivBar]; exact hQe z hz⟩
  have hle : ∃ P : MvPolynomial (Fin 5) ℂ, wDeg w5 P ≤ k + l ∧ ∀ z ∈ openUnitDisk,
      mixedWirtingerDeriv k l (alphaBetaKernel α β) z =
        eval (fun i ↦ coord5 i z) P * alphaBetaKernel α β z := by
    have hl : ∀ m : ℕ, ∃ P : MvPolynomial (Fin 5) ℂ, wDeg w5 P ≤ m ∧ ∀ z ∈ openUnitDisk,
        mixedWirtingerDeriv 0 m (alphaBetaKernel α β) z =
          eval (fun i ↦ coord5 i z) P * alphaBetaKernel α β z := fun m ↦ by
      induction m with
      | zero =>
        exact ⟨1, by simpa [MvPolynomial.C_1] using (wDeg_C w5 (1 : ℂ)).le, fun _ _ ↦ by simp⟩
      | succ m ihm =>
        obtain ⟨P, _, h⟩ := ihm; obtain ⟨Q, _, hQ⟩ := step_zbar 0 m P h; exact ⟨Q, by omega, hQ⟩
    induction k with
    | zero => obtain ⟨P, _, h⟩ := hl l; exact ⟨P, by omega, h⟩
    | succ k ihk =>
      obtain ⟨P, _, h⟩ := ihk; obtain ⟨Q, _, hQ⟩ := step_z k l P h; exact ⟨Q, by omega, hQ⟩
  obtain ⟨P, hdeg, heq⟩ := hle; simp_rw [wDeg_w5] at hdeg
  cases hkl : k + l with
  | zero => exact ⟨P, by omega, fun z hz ↦ by rw [heq z hz, hc_ev z]⟩
  | succ N =>
    by_cases hfull : P.support.sup uvwDeg = N + 1
    · exact ⟨P, hfull, fun z hz ↦ by rw [heq z hz, hc_ev z]⟩
    let m₁ : Fin 5 →₀ ℕ := Finsupp.single 1 (N + 1)
    let m₂ : Fin 5 →₀ ℕ := Finsupp.single 1 (N + 1) + Finsupp.single 3 1
    let m₀ : Fin 5 →₀ ℕ := Finsupp.single 1 N
    let H : MvPolynomial (Fin 5) ℂ := monomial m₁ 1 - monomial m₂ 1 - monomial m₀ 1
    have hH_deg : H.support.sup uvwDeg ≤ N + 1 := by
      simp_rw [← wDeg_w5]
      refine (wDeg_sub w5 _ _).trans (max_le ((wDeg_sub w5 _ _).trans (max_le ?_ ?_)) ?_) <;>
        simpa only [wDeg_w5] using (monomial_sup_le uvwDeg _ 1).trans (by simp [m₁, m₂, m₀, uvwDeg])
    have hu_m1 : uvwDeg m₁ = N + 1 := by simp [m₁, uvwDeg]
    have hm1_P : P.coeff m₁ = 0 := by
      by_contra hne
      have hle' : N + 1 ≤ P.support.sup uvwDeg :=
        hu_m1 ▸ Finset.le_sup (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hm1_H : H.coeff m₁ = 1 := by
      have h12 : m₂ ≠ m₁ := fun h ↦ by have := congr_arg (· 3) h; simp [m₁, m₂] at this
      have h10 : m₀ ≠ m₁ := fun h ↦ by have := congr_arg (· 1) h; simp [m₁, m₀] at this
      simp [H, AddMonoidAlgebra.coeff_sub, MvPolynomial.coeff_monomial, h12, h10]
    refine ⟨P + H, lift_wDeg_eq uvwDeg P H m₁ (N + 1) (by omega) hH_deg hu_m1
      hm1_P (by rw [hm1_H]; exact one_ne_zero), fun z hz ↦ ?_⟩
    have hm (m : Fin 5 →₀ ℕ) : eval (fun i ↦ coord5 i z) (monomial m 1) =
        kernelVarU z ^ m 0 * kernelVarV z ^ m 1 * kernelVarW z ^ m 2 *
          z ^ m 3 * (star z) ^ m 4 := by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_five]; rfl
    have hH0 : eval (fun i ↦ coord5 i z) H = 0 := by
      simp only [H, map_sub, hm, m₁, m₂, m₀, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, mul_one, one_mul,
        pow_succ']
      linear_combination -(kernelVarV z ^ N) * self_mul_kernelVarV hz
    rw [heq z hz, ← hc_ev z, map_add, hH0, add_zero]

/-- **Lemma `\ref{polinom}` (`main.tex:560-588`)**: explicit `N`-function polynomial
representation over `ℂ` with exact total degree `k + l` in `(U, V, W)`. -/
theorem lemma_polinom (α β : ℂ) (k l : ℕ) :
    ∃ (N : ℕ) (f : Fin N → ℂ → ℂ) (P : MvPolynomial (Fin (3 + N)) ℂ),
      (∀ i, ContDiff ℝ ⊤ (f i)) ∧ P.support.sup (fun d ↦ d 0 + d 1 + d 2) = k + l ∧
      ∀ z ∈ openUnitDisk, mixedWirtingerDeriv k l (alphaBetaKernel α β) z =
        eval (fun i : Fin (3 + N) ↦ if h : i.1 < 3 then
          ![kernelVarU z, kernelVarV z, kernelVarW z] ⟨i.1, h⟩
          else f ⟨i.1 - 3, by omega⟩ z) P * alphaBetaKernel α β z := by
  obtain ⟨P, hdeg, heq⟩ := polinom_fin5 α β k l
  refine ⟨2, ![id, star], P, fun i ↦ ?_, hdeg, fun z hz ↦ ?_⟩
  · fin_cases i
    · exact contDiff_id
    · exact Complex.conjCLE.contDiff
  · rw [heq z hz, show ![kernelVarU z, kernelVarV z, kernelVarW z, z, star z] =
      (fun i : Fin (3 + 2) ↦ if h : i.1 < 3 then
        ![kernelVarU z, kernelVarV z, kernelVarW z] ⟨i.1, h⟩
        else (![id, star] : Fin 2 → ℂ → ℂ) ⟨i.1 - 3, by omega⟩ z) from by
      ext i; fin_cases i <;> rfl]

/-- **Lemma `\ref{polinom}` (`main.tex:560-588`, polynomial over `C^\infty(\mathbb{C})`)**:
`\partial^k \overline{\partial}^l u_{\alpha,\beta}` is a polynomial of exact total degree
`k + l` in `U, V, W` over `C^\infty(\mathbb{C})` times `u_{\alpha,\beta}`. -/
theorem lemma_polinom_over_smooth (α β : ℂ) (k l : ℕ) :
    ∃ P : MvPolynomial (Fin 3) (ℂ → ℂ),
      (∀ m ∈ P.support, ContDiff ℝ ⊤ (P.coeff m)) ∧ P.totalDegree = k + l ∧
      ∀ z ∈ openUnitDisk, mixedWirtingerDeriv k l (alphaBetaKernel α β) z =
        eval ![kernelVarU z, kernelVarV z, kernelVarW z]
          (P.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)) * alphaBetaKernel α β z := by
  obtain ⟨P5, hP5_deg, hP5_eq⟩ := polinom_fin5 α β k l
  let proj : (Fin 5 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun d ↦
    Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)
  let Q : MvPolynomial (Fin 3) (ℂ → ℂ) := ∑ d ∈ P5.support,
    monomial (proj d) (fun z ↦ P5.coeff d * z ^ d 3 * (star z) ^ d 4)
  have hQ_cd : ∀ m, ContDiff ℝ ⊤ (Q.coeff m) := fun m ↦ by
    classical
    rw [show Q.coeff m = fun z ↦ ∑ d ∈ P5.support,
        if proj d = m then P5.coeff d * z ^ d 3 * (star z) ^ d 4 else 0 from by
      ext z; simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl]
    refine ContDiff.sum fun d _ ↦ ?_; split_ifs
    · exact (contDiff_const.mul (contDiff_id.pow _)).mul (Complex.conjCLE.contDiff.pow _)
    · exact contDiff_const
  have hQ_deg : Q.totalDegree ≤ k + l := MvPolynomial.totalDegree_finsetSum_le fun d hd ↦
    (MvPolynomial.totalDegree_monomial_le _ _).trans <| by
      change (proj d).sum (fun _ e ↦ e) ≤ _; rw [fin3_sum]
      have : uvwDeg d ≤ P5.support.sup uvwDeg := Finset.le_sup hd
      simp [proj, uvwDeg] at this ⊢; omega
  have hQ_eq : ∀ z ∈ openUnitDisk, mixedWirtingerDeriv k l (alphaBetaKernel α β) z =
      eval ![kernelVarU z, kernelVarV z, kernelVarW z]
        (Q.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)) * alphaBetaKernel α β z := fun z hz ↦ by
    rw [hP5_eq z hz]; congr 1; rw [MvPolynomial.eval_eq']
    simp only [Q, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
      Pi.evalRingHom_apply, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      Fin.prod_univ_five]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hp : proj d 0 = d 0 ∧ proj d 1 = d 1 ∧ proj d 2 = d 2 :=
      ⟨by simp [proj], by simp [proj], by simp [proj]⟩
    rw [hp.1, hp.2.1, hp.2.2]
    change P5.coeff d * (kernelVarU z ^ d 0 * kernelVarV z ^ d 1 * kernelVarW z ^ d 2 *
        z ^ d 3 * (star z) ^ d 4) = (P5.coeff d * z ^ d 3 * (star z) ^ d 4) *
      (kernelVarU z ^ d 0 * kernelVarV z ^ d 1 * kernelVarW z ^ d 2); ring
  cases hkl : k + l with | zero => exact ⟨Q, fun m _ ↦ hQ_cd m, by omega, hQ_eq⟩ | succ N =>
    by_cases heq_deg : Q.totalDegree = N + 1; · exact ⟨Q, fun m _ ↦ hQ_cd m, heq_deg, hQ_eq⟩
    let m₁ : Fin 3 →₀ ℕ := Finsupp.single 1 (N + 1); let m₀ : Fin 3 →₀ ℕ := Finsupp.single 1 N
    let H : MvPolynomial (Fin 3) (ℂ → ℂ) := monomial m₁ (fun z ↦ 1 - z) - monomial m₀ 1
    have hH_deg : H.totalDegree ≤ N + 1 := by
      rw [← wDeg_one_eq_totalDegree]
      refine (wDeg_sub _ _ _).trans (max_le ?_ ?_) <;> rw [wDeg_one_eq_totalDegree] <;>
        refine (monomial_sup_le _ _ _).trans ?_ <;> rw [fin3_sum] <;> simp [m₁, m₀]
    have hm1_Q : Q.coeff m₁ = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt <| by
      change _ < m₁.sum (fun _ e ↦ e); rw [fin3_sum]; simp [m₁]; omega
    have hm1_H : H.coeff m₁ = fun z ↦ 1 - z := by
      have h01 : m₀ ≠ m₁ := fun h ↦ by have := congr_arg (· 1) h; simp [m₀, m₁] at this
      simp [H, MvPolynomial.coeff_monomial, h01]
    refine ⟨Q + H, fun m _ ↦ ?_, lift_wDeg_eq (fun m ↦ m.sum fun _ e ↦ e) Q H m₁ (N + 1)
      (by change Q.totalDegree ≤ N + 1; omega) hH_deg (by rw [fin3_sum]; simp [m₁]) hm1_Q
      (fun h0 ↦ by have := congr_fun (hm1_H ▸ h0) 0; simp at this), fun z hz ↦ ?_⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
        Finsupp.sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      refine (hQ_cd m).add (ContDiff.sub ?_ ?_) <;> split_ifs <;>
        first | exact contDiff_const | exact contDiff_const.sub contDiff_id
    · rw [map_add, MvPolynomial.eval_add]
      have hH0 : eval ![kernelVarU z, kernelVarV z, kernelVarW z]
          (H.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)) = 0 := by
        have hv : ![kernelVarU z, kernelVarV z, kernelVarW z] 1 = kernelVarV z := rfl
        simp only [H, map_sub, MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
          Pi.evalRingHom_apply, Pi.one_apply, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, m₁, m₀,
          Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, pow_zero, mul_one,
          hv, pow_succ', ← mul_assoc]
        have h1 : (1 - z) * kernelVarV z = 1 := by
          rw [kernelVarV_apply]; exact mul_inv_cancel₀ (one_sub_ne_zero hz)
        linear_combination (kernelVarV z ^ N) * h1
      rw [hH0, add_zero, hQ_eq z hz]
end PolynomialStructure

section PointwiseAndLpBounds
/-- **Proposition `\ref{visiuab}` (`main.tex:594-603`)**: for `\alpha, \beta \in \mathbb{C}`
and `k, l \in \mathbb{N}`, `|\partial^k \overline{\partial}^l u_{\alpha,\beta}(z)| \le
C_{\alpha,\beta,k,l} |u_{\alpha,\beta}(z)| / (1 - |z|^2)^{k+l}` on `\mathbb{D}`. -/
theorem proposition_visiuab (α β : ℂ) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ openUnitDisk,
      ‖mixedWirtingerDeriv k l (alphaBetaKernel α β) z‖ ≤
        C * ‖alphaBetaKernel α β z‖ / (1 - ‖z‖ ^ 2) ^ (k + l) := by
  obtain ⟨P, hP_deg, hP_eq⟩ := polinom_fin5 α β k l
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖ * (2 : ℝ) ^ (k + l),
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun z hz ↦ ?_⟩
  have hr := one_sub_norm_sq_pos hz; have hz1 : ‖z‖ ≤ 1 := (mem_openUnitDisk_iff.mp hz).le
  have h1z : (1 - ‖z‖ ^ 2) / 2 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; nlinarith [norm_nonneg z]
  have hU : ‖kernelVarU z‖ ≤ 2 / (1 - ‖z‖ ^ 2) := by
    rw [kernelVarU_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, ← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hr.le
  have hV : ‖kernelVarV z‖ ≤ 2 / (1 - ‖z‖ ^ 2) := by
    rw [kernelVarV_apply, norm_inv, ← one_div,
      show 2 / (1 - ‖z‖ ^ 2) = 1 / ((1 - ‖z‖ ^ 2) / 2) by field_simp [hr.ne']]
    exact one_div_le_one_div_of_le (by positivity) h1z
  have hW : ‖kernelVarW z‖ ≤ 2 / (1 - ‖z‖ ^ 2) := by
    rwa [kernelVarW_apply, show 1 - star z = star (1 - z) by simp, norm_inv, norm_star,
      ← norm_inv, ← kernelVarV_apply]
  have h1le : 1 ≤ 2 / (1 - ‖z‖ ^ 2) := (one_le_div hr).mpr (by nlinarith [sq_nonneg ‖z‖])
  let v := ![kernelVarU z, kernelVarV z, kernelVarW z, z, star z]
  have hsum : ‖∑ d ∈ P.support, P.coeff d * ∏ i, v i ^ d i‖ ≤
      (∑ d ∈ P.support, ‖P.coeff d‖ * (2 : ℝ) ^ (k + l)) / (1 - ‖z‖ ^ 2) ^ (k + l) := by
    refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_div]; refine Finset.sum_le_sum fun d hd ↦ ?_
    simp only [norm_mul, norm_pow, Fin.prod_univ_five]
    have hp {x : ℂ} (hx : ‖x‖ ≤ 2 / (1 - ‖z‖ ^ 2)) (m : ℕ) := pow_le_pow_left₀ (norm_nonneg x) hx m
    have h012 : ‖v 0‖ ^ d 0 * ‖v 1‖ ^ d 1 * ‖v 2‖ ^ d 2 ≤ (2 / (1 - ‖z‖ ^ 2)) ^ uvwDeg d := by
      change _ ≤ (2 / (1 - ‖z‖ ^ 2)) ^ (d 0 + d 1 + d 2); rw [pow_add, pow_add]
      exact mul_le_mul (mul_le_mul (hp hU _) (hp hV _) (by positivity) (by positivity))
        (hp hW _) (by positivity) (by positivity)
    have h34 : ‖v 3‖ ^ d 3 * ‖v 4‖ ^ d 4 ≤ 1 :=
      (mul_le_mul (by simpa [v] using pow_le_one₀ (norm_nonneg _) hz1)
        (by simpa [v] using pow_le_one₀ (norm_nonneg _) hz1)
        (by positivity) zero_le_one).trans_eq (one_mul 1)
    have hprod : ‖v 0‖ ^ d 0 * ‖v 1‖ ^ d 1 * ‖v 2‖ ^ d 2 * ‖v 3‖ ^ d 3 * ‖v 4‖ ^ d 4 ≤
        (2 / (1 - ‖z‖ ^ 2)) ^ uvwDeg d := by
      rw [mul_assoc (‖v 0‖ ^ d 0 * ‖v 1‖ ^ d 1 * ‖v 2‖ ^ d 2)]
      simpa using mul_le_mul h012 h34 (by positivity) (by positivity)
    have hdeg : uvwDeg d ≤ k + l := hP_deg ▸ Finset.le_sup hd
    exact (mul_le_mul_of_nonneg_left (hprod.trans (pow_le_pow_right₀ h1le hdeg))
      (norm_nonneg _)).trans_eq (by rw [div_pow]; ring)
  rw [hP_eq z hz, norm_mul, MvPolynomial.eval_eq']
  exact (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans_eq (by ring)

private lemma continuous_comp_mul_unitCircleParam {f : ℂ → ℂ} (hf : ContinuousOn f openUnitDisk)
    {z : ℂ} (hz : z ∈ openUnitDisk) : Continuous fun θ : ℝ ↦ f (z * star (unitCircleParam θ)) :=
  continuousOn_univ.mp <| hf.comp
    (continuous_const.mul (continuous_star.comp Complex.continuous_unitCircleParam)).continuousOn
    fun θ _ ↦ mul_star_mem hz <| mem_unitCircleSet_iff.mpr (Complex.norm_unitCircleParam θ)
private lemma integrable_norm_u_mul_star {α β : ℂ} {z : ℂ} (hz : z ∈ openUnitDisk) :
    Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖) unitCircleMeasure :=
  Complex.integrable_unitCircleMeasure_iff.mpr
    ((continuous_comp_mul_unitCircleParam (contDiffOn_alphaBetaKernel α β).continuousOn
      hz).norm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
private lemma integrable_norm_u_mul_norm_phi {α β : ℂ} {z : ℂ} (hz : z ∈ openUnitDisk)
    {φ : ℂ → ℂ} (hφ : Integrable φ unitCircleMeasure) :
    Integrable (fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖) unitCircleMeasure := by
  obtain ⟨Bu, hBu⟩ := Complex.isCompact_unitCircleSet.exists_bound_of_continuousOn <|
    (contDiffOn_alphaBetaKernel α β).continuousOn.comp
      (continuous_const.mul continuous_star).continuousOn fun _ hζ ↦ mul_star_mem hz hζ
  exact (hφ.norm.const_mul (max Bu 0)).mono'
    ((integrable_norm_u_mul_star hz).aestronglyMeasurable.mul hφ.aestronglyMeasurable.norm) <|
    ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right ((hBu ζ hζ).trans (le_max_left _ _)) (norm_nonneg _)
private lemma norm_mixedWirtingerDeriv_alphaBetaPoissonIntegral_le (α β : ℂ) (k l : ℕ) {C₀ : ℝ}
    (hC₀ : ∀ w ∈ openUnitDisk, ‖mixedWirtingerDeriv k l (alphaBetaKernel α β) w‖ ≤
      C₀ * ‖alphaBetaKernel α β w‖ / (1 - ‖w‖ ^ 2) ^ (k + l))
    {φ : ℂ → ℂ} (hφ : Integrable φ unitCircleMeasure) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z‖ ≤
      C₀ * ‖alphaBetaNormConst α β‖ / (1 - ‖z‖ ^ 2) ^ (k + l) *
        ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure := by
  have hint_rhs := integrable_norm_u_mul_norm_phi (α := α) (β := β) hz hφ
  have hmeas : AEStronglyMeasurable (fun ζ ↦ (star ζ) ^ k * ζ ^ l *
      mixedWirtingerDeriv k l (alphaBetaKernel α β) (z * star ζ) * φ ζ) unitCircleMeasure :=
    (Complex.aestronglyMeasurable_unitCircleMeasure_iff.mpr <| Continuous.aestronglyMeasurable <|
      (((continuous_star.comp Complex.continuous_unitCircleParam).pow k).mul
        (Complex.continuous_unitCircleParam.pow l)).mul <| continuous_comp_mul_unitCircleParam
        (contDiffOn_mixedWirtingerDeriv k l (contDiffOn_alphaBetaKernel α β)).continuousOn hz).mul
      hφ.aestronglyMeasurable
  have hpt : ∀ᵐ ζ ∂unitCircleMeasure,
      ‖(star ζ) ^ k * ζ ^ l * mixedWirtingerDeriv k l (alphaBetaKernel α β) (z * star ζ) * φ ζ‖ ≤
        (C₀ / (1 - ‖z‖ ^ 2) ^ (k + l)) * (‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖) := by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    have hbd := hC₀ (z * star ζ) (mul_star_mem hz hζ); rw [norm_mul_star_eq z hζ] at hbd
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star, mem_unitCircleSet_iff.mp hζ,
      one_pow, one_pow, mul_one, one_mul]
    exact (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)).trans_eq (by ring)
  rw [mixedWirtingerDeriv_alphaBetaPoissonIntegral α β hφ k l hz, norm_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((hint_rhs.const_mul (C₀ / (1 - ‖z‖ ^ 2) ^ (k + l))).mono' hmeas.norm
      (hpt.mono fun _ hζ ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)]))
      (hint_rhs.const_mul _) hpt).trans_eq (integral_const_mul _ _)))
    (norm_nonneg _)).trans_eq (by ring)
private lemma norm_alphaBetaKernel_mul_star_le_inv {α β : ℂ} (hre : -1 < α.re + β.re)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) :
    ‖alphaBetaKernel α β (z * star ζ)‖ ≤
      Real.exp (π / 2 * |α.im - β.im|) * (2 : ℝ) ^ (α.re + β.re + 2) / (1 - ‖z‖ ^ 2) := by
  have hr := one_sub_norm_sq_pos hz
  have hden : (1 - ‖z‖ ^ 2) / 2 ≤ ‖1 - z * star ζ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z * star ζ)
    rw [norm_one, norm_mul_star_eq z hζ] at this; nlinarith [norm_nonneg z]
  have hdiv : Real.exp (π / 2 * |α.im - β.im|) * (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) /
      ‖1 - z * star ζ‖ ^ (α.re + β.re + 2) ≤
      Real.exp (π / 2 * |α.im - β.im|) * (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) /
        ((1 - ‖z‖ ^ 2) / 2) ^ (α.re + β.re + 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) hden (by linarith))
  refine (norm_alphaBetaKernel_le α β (mul_star_mem hz hζ)).trans ?_
  rw [norm_mul_star_eq z hζ]; refine hdiv.trans_eq ?_
  rw [Real.div_rpow hr.le (by positivity), div_div_eq_mul_div,
    show (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 2) = (1 - ‖z‖ ^ 2) ^ (α.re + β.re + 1) *
      (1 - ‖z‖ ^ 2) ^ (1 : ℝ) from by rw [← Real.rpow_add hr]; congr 1; ring, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hr _).ne']

/-- **Theorem `\ref{estkluab}` (`p = \infty`, `main.tex:622-630`)**. -/
theorem theorem_estkluab_top {α β : ℂ} (hre : -1 < α.re + β.re) (k l : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {φ : ℂ → ℂ}, MemLp φ ⊤ unitCircleMeasure →
      ∀ {z : ℂ}, z ∈ openUnitDisk →
        ‖mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z‖ ≤
          C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
            (Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2) *
            (eLpNorm φ ⊤ unitCircleMeasure).toReal / (1 - ‖z‖ ^ 2) ^ (k + l) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := proposition_visiuab α β k l
  refine ⟨C₀, hC₀_nn, fun {φ} hφ {z} hz ↦ ?_⟩
  have hr := one_sub_norm_sq_pos hz; have := isProbabilityMeasure_unitCircleMeasure
  have hint_φ := memLp_one_iff_integrable.mp (hφ.mono_exponent le_top)
  have hae : ∀ᵐ ζ ∂unitCircleMeasure, ‖φ ζ‖ ≤ (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup φ unitCircleMeasure] with ζ hζ
    rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable, ← ENNReal.ofReal_toReal hφ.eLpNorm_ne_top,
      eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal ENNReal.toReal_nonneg, ENNReal.coe_le_coe] at hζ
    exact NNReal.coe_le_coe.mpr hζ
  have hint_bd : ∫ ζ, ‖alphaBetaKernel α β (z * star ζ)‖ * ‖φ ζ‖ ∂unitCircleMeasure ≤
      Real.exp (π / 2 * |α.im - β.im|) *
        (Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2) *
        (eLpNorm φ ⊤ unitCircleMeasure).toReal := by
    refine (integral_mono_ae (integrable_norm_u_mul_norm_phi hz hint_φ)
      ((integrable_norm_u_mul_star hz).mul_const _) <|
      hae.mono fun _ hζ ↦ mul_le_mul_of_nonneg_left hζ (norm_nonneg _)).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ((integral_norm_alphaBetaKernel_le hre hz).trans_eq (by ring))
      ENNReal.toReal_nonneg
  exact (norm_mixedWirtingerDeriv_alphaBetaPoissonIntegral_le α β k l hC₀ hint_φ hz).trans <|
    (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by ring)

/-- **Theorem `\ref{estkluab}` (`p = 1`, `main.tex:631-635`)**. -/
theorem theorem_estkluab_one {α β : ℂ} (hre : -1 < α.re + β.re) (k l : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {φ : ℂ → ℂ}, MemLp φ 1 unitCircleMeasure →
      ∀ {z : ℂ}, z ∈ openUnitDisk →
        ‖mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z‖ ≤
          C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
            (2 : ℝ) ^ (α.re + β.re + 2) * (eLpNorm φ 1 unitCircleMeasure).toReal /
            (1 - ‖z‖ ^ 2) ^ (k + l + 1) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := proposition_visiuab α β k l
  refine ⟨C₀, hC₀_nn, fun {φ} hφ {z} hz ↦ ?_⟩
  have hr := one_sub_norm_sq_pos hz; have hint_φ := memLp_one_iff_integrable.mp hφ
  let E₁ := Real.exp (π / 2 * |α.im - β.im|) * (2 : ℝ) ^ (α.re + β.re + 2) / (1 - ‖z‖ ^ 2)
  have hL1 : ∫ ζ, ‖φ ζ‖ ∂unitCircleMeasure = (eLpNorm φ 1 unitCircleMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hφ.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_φ,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hint_bd := (integral_mono_ae (integrable_norm_u_mul_norm_phi hz hint_φ)
    (hint_φ.norm.const_mul E₁) <| ae_mem_unitCircleSet.mono fun _ hζ ↦
      mul_le_mul_of_nonneg_right (norm_alphaBetaKernel_mul_star_le_inv hre hz hζ)
        (norm_nonneg _)).trans_eq <| by rw [integral_const_mul, hL1]
  refine (norm_mixedWirtingerDeriv_alphaBetaPoissonIntegral_le α β k l hC₀ hint_φ hz).trans <|
    (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq ?_
  dsimp only [E₁]; rw [pow_succ]; field_simp [hr.ne']; ring

/-- **Theorem `\ref{estkluab}` (`1 < p < \infty`, `main.tex:636-647`)**. -/
theorem theorem_estkluab_of_one_lt_lt_top {α β : ℂ} (hre : -1 < α.re + β.re) (k l : ℕ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {φ : ℂ → ℂ}, MemLp φ p unitCircleMeasure →
      ∀ {z : ℂ}, z ∈ openUnitDisk →
        let q := p.toReal / (p.toReal - 1)
        ‖mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z‖ ≤
          C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
            (Real.Gamma (q * (α.re + β.re + 2) - 1) /
              Real.Gamma (q * (α.re + β.re + 2) / 2) ^ 2) ^ (1 - 1 / p.toReal) *
            (eLpNorm φ p unitCircleMeasure).toReal /
            (1 - ‖z‖ ^ 2) ^ ((k + l : ℝ) + 1 / p.toReal) := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := proposition_visiuab α β k l
  refine ⟨C₀, hC₀_nn, fun {φ} hφ {z} hz ↦ ?_⟩; dsimp only
  have := isProbabilityMeasure_unitCircleMeasure
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top.ne
  have hp1_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top.ne hp1
  let q : ℝ := p.toReal / (p.toReal - 1)
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have : qE.HolderConjugate p := ENNReal.holderConjugate_iff.mpr <| by
    have hinv : q⁻¹ + p.toReal⁻¹ = 1 := by
      dsimp [q]; field_simp [hp_pos.ne', (by linarith : p.toReal - 1 ≠ 0)]; ring
    rw [show qE⁻¹ = ENNReal.ofReal q⁻¹ from (ENNReal.ofReal_inv_of_pos (by linarith)).symm,
      show p⁻¹ = ENNReal.ofReal p.toReal⁻¹ by
        conv_lhs => rw [← ENNReal.ofReal_toReal hp_top.ne, ← ENNReal.ofReal_inv_of_pos hp_pos],
      ← ENNReal.ofReal_add (by positivity) (by positivity), hinv, ENNReal.ofReal_one]
  have hr := one_sub_norm_sq_pos hz; let u : ℂ → ℝ := fun ζ ↦ ‖alphaBetaKernel α β (z * star ζ)‖
  have hhold := TauCeti.enorm_integral_mul_le (𝕜 := ℝ) (μ := unitCircleMeasure) (p := qE) (q := p)
    (u := u) (v := fun ζ ↦ ‖φ ζ‖)
  have hint_uq : Integrable (fun ζ ↦ u ζ ^ q) unitCircleMeasure :=
    Complex.integrable_unitCircleMeasure_iff.mpr ((Continuous.rpow_const (p := q)
      ((continuous_comp_mul_unitCircleParam (contDiffOn_alphaBetaKernel α β).continuousOn hz).norm)
      fun _ ↦ Or.inr (by linarith)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have heLp_u : eLpNorm u qE unitCircleMeasure =
      ENNReal.ofReal ((∫ ζ, u ζ ^ q ∂unitCircleMeasure) ^ (1 / q)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        ENNReal.ofReal_ne_top (integrable_norm_u_mul_star hz).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith),
      show (∫⁻ ζ, ‖u ζ‖ₑ ^ q ∂unitCircleMeasure) = ENNReal.ofReal (∫ ζ, u ζ ^ q ∂unitCircleMeasure)
        from ((lintegral_congr fun _ ↦ by rw [Real.eNorm_of_nonneg (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]).trans
          (ofReal_integral_eq_lintegral_ofReal hint_uq (ae_of_all _ fun _ ↦ by positivity)).symm),
      ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  rw [Real.eNorm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    heLp_u, eLpNorm_norm φ hφ.aestronglyMeasurable, ← ENNReal.ofReal_toReal hφ.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ by positivity) _) ENNReal.toReal_nonneg)] at hhold
  let G := Real.Gamma (q * (α.re + β.re + 2) - 1) / Real.Gamma (q * (α.re + β.re + 2) / 2) ^ 2
  have hG_pos : 0 ≤ G := div_nonneg (Real.Gamma_pos_of_pos (by nlinarith)).le (sq_nonneg _)
  have hest : (∫ ζ, u ζ ^ q ∂unitCircleMeasure) ^ (1 / q) ≤
      (Real.exp (q * π / 2 * |α.im - β.im|) * G * (1 - ‖z‖ ^ 2) ^ (1 - q)) ^ (1 / q) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      ((lemma_estuabp hre hq1.le hz).trans_eq (by dsimp [G]; ring)) (by positivity)
  have hq_exp : 1 / q = 1 - 1 / p.toReal := by dsimp [q]; field_simp [hp_pos.ne']
  have hrpow_id : (Real.exp (q * π / 2 * |α.im - β.im|) * G * (1 - ‖z‖ ^ 2) ^ (1 - q)) ^ (1 / q) =
      Real.exp (π / 2 * |α.im - β.im|) * G ^ (1 - 1 / p.toReal) *
        (1 - ‖z‖ ^ 2) ^ (-(1 / p.toReal)) := by
    rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hG_pos) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (Real.exp_pos _).le hG_pos, ← Real.exp_mul,
      show q * π / 2 * |α.im - β.im| * (1 / q) = π / 2 * |α.im - β.im| by
        field_simp [(zero_lt_one.trans hq1).ne'], ← Real.rpow_mul hr.le, hq_exp,
      show (1 - q) * (1 - 1 / p.toReal) = -(1 / p.toReal) by
        rw [← hq_exp]; dsimp [q]; field_simp [hp_pos.ne', (by linarith : p.toReal - 1 ≠ 0)]; ring]
  have hden_eq : ((1 - ‖z‖ ^ 2) ^ ((k + l : ℝ) + 1 / p.toReal))⁻¹ =
      (1 - ‖z‖ ^ 2) ^ (-(1 / p.toReal)) * ((1 - ‖z‖ ^ 2) ^ (k + l))⁻¹ := by
    rw [Real.rpow_neg hr.le, ← Real.rpow_natCast (1 - ‖z‖ ^ 2) (k + l), Real.rpow_add hr,
      Nat.cast_add]; field_simp [hr.ne']
  refine (norm_mixedWirtingerDeriv_alphaBetaPoissonIntegral_le α β k l hC₀
    (memLp_one_iff_integrable.mp (hφ.mono_exponent hp1.le)) hz).trans <|
    (mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right (hest.trans_eq hrpow_id)
      ENNReal.toReal_nonneg)) (by positivity)).trans_eq ?_
  rw [div_eq_mul_inv _ ((1 - ‖z‖ ^ 2) ^ (k + l)),
    div_eq_mul_inv _ ((1 - ‖z‖ ^ 2) ^ ((k + l : ℝ) + 1 / p.toReal)), hden_eq]
  dsimp only [G, q]; ring

/-- **Theorem `\ref{estkluab}` (`main.tex:606-648`)**: for `\Re\alpha + \Re\beta > -1`,
`k, l \in \mathbb{N}`, `1 \le p \le \infty`, and `\varphi \in L^p(\mathbb{T})`,
`|\partial^k \overline{\partial}^l P_{\alpha,\beta}[\varphi](z)| \le
C_{\alpha,\beta,k,l,p} \|\varphi\|_p / (1 - |z|^2)^{k + l + 1/p}` on `\mathbb{D}`. -/
theorem theorem_estkluab {α β : ℂ} (hre : -1 < α.re + β.re) (k l : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {φ : ℂ → ℂ}, MemLp φ p unitCircleMeasure → ∀ {z : ℂ}, z ∈ openUnitDisk →
      ‖mixedWirtingerDeriv k l (alphaBetaPoissonIntegral α β φ) z‖ ≤
        C * (eLpNorm φ p unitCircleMeasure).toReal /
          (1 - ‖z‖ ^ 2) ^ ((k + l : ℝ) + if p = ⊤ then 0 else 1 / p.toReal) := by
  by_cases hp_top : p = ⊤
  · subst hp_top; obtain ⟨C₀, hC₀, hbd⟩ := theorem_estkluab_top hre k l
    have hG : 0 ≤ Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2 :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (sq_nonneg _)
    exact ⟨C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
        (Real.Gamma (α.re + β.re + 1) / Real.Gamma ((α.re + β.re) / 2 + 1) ^ 2),
      by positivity, fun {φ} hφ {z} hz ↦ by
        simpa only [↓reduceIte, add_zero, ← Nat.cast_add, Real.rpow_natCast] using hbd hφ hz⟩
  · by_cases hp1 : p = 1
    · subst hp1; obtain ⟨C₀, hC₀, hbd⟩ := theorem_estkluab_one hre k l
      exact ⟨C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
          (2 : ℝ) ^ (α.re + β.re + 2), by positivity, fun {φ} hφ {z} hz ↦ by
        simpa only [ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, div_one, ← Nat.cast_add,
          ← Nat.cast_add_one, Real.rpow_natCast] using hbd hφ hz⟩
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      obtain ⟨C₀, hC₀, hbd⟩ :=
        theorem_estkluab_of_one_lt_lt_top hre k l hp_gt (lt_top_iff_ne_top.mpr hp_top)
      let q := p.toReal / (p.toReal - 1)
      have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp_gt
      have hq_pos : 0 < q * (α.re + β.re + 2) - 1 := by
        have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith)]; linarith
        nlinarith
      have hG : 0 ≤ (Real.Gamma (q * (α.re + β.re + 2) - 1) /
          Real.Gamma (q * (α.re + β.re + 2) / 2) ^ 2) ^ (1 - 1 / p.toReal) :=
        Real.rpow_nonneg (div_nonneg (Real.Gamma_pos_of_pos hq_pos).le (sq_nonneg _)) _
      exact ⟨C₀ * ‖alphaBetaNormConst α β‖ * Real.exp (π / 2 * |α.im - β.im|) *
          (Real.Gamma (q * (α.re + β.re + 2) - 1) /
            Real.Gamma (q * (α.re + β.re + 2) / 2) ^ 2) ^ (1 - 1 / p.toReal),
        by positivity, fun {φ} hφ {z} hz ↦ by simpa only [hp_top, ↓reduceIte] using hbd hφ hz⟩
end PointwiseAndLpBounds

end Papers.arxiv_2312_06894
