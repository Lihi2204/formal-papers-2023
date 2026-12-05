module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FinCases

/-!
# Sturm–Liouville Operators with Frozen Argument: Potentials, Modes, and Sequence Norms

Foundational definitions in Lean with standard Lean axioms for Maria Kuznetsova,
*Uniform stability of recovering the Sturm-Liouville operators with frozen argument*
(`arXiv:2304.02090v1`, `main.tex`).

This module constructs the complex potential space $L_2(0, \pi; \mathbb{C})$, trigonometric
boundary modes $\varphi_\alpha$, asymptotic nodes $z_n = n - (\alpha + \beta)/2$, index sets
$\Omega$ and $\overline{\Omega}$, potential Fourier coefficients $\xi_n$, and guarded sequence
norms $\|\cdot\|_{\ell_2}$ and $\|\cdot\|_{\mathbf{a}}$.

## Main declarations

* **Potential space**: `Papers.arxiv_2304_02090.PotentialL2`,
  `Papers.arxiv_2304_02090.memLp_potentialL2`,
  `Papers.arxiv_2304_02090.integrableOn_potentialL2`,
  `Papers.arxiv_2304_02090.intervalIntegrable_potentialL2_pi`,
  `Papers.arxiv_2304_02090.intervalIntegrable_potentialL2`,
  `Papers.arxiv_2304_02090.intervalIntegrable_potentialL2_mul_continuousOn`,
  `Papers.arxiv_2304_02090.potentialL2OfMemLp`,
  `Papers.arxiv_2304_02090.coeFn_potentialL2OfMemLp_ae`.
* **Modes, nodes, index sets, and Fourier coefficients**: `Papers.arxiv_2304_02090.trigMode`,
  `Papers.arxiv_2304_02090.modeDiff`, `Papers.arxiv_2304_02090.modeComplDiff`,
  `Papers.arxiv_2304_02090.asympNode`, `Papers.arxiv_2304_02090.zeroTriggerSet`,
  `Papers.arxiv_2304_02090.activeSpecSet`, `Papers.arxiv_2304_02090.potentialCoeff`.
* **Sequence norms**: `Papers.arxiv_2304_02090.ell2SeqNorm`,
  `Papers.arxiv_2304_02090.weightedSpecSeq`, `Papers.arxiv_2304_02090.weightedSpecNorm`,
  `Papers.arxiv_2304_02090.ell2SeqNorm_le_weightedSpecNorm`,
  `Papers.arxiv_2304_02090.norm_apply_le_weightedSpecNorm`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 1, potential space and inverse problem setup (`lines 54–105`): `PotentialL2`,
    `trigMode`, `asympNode`, `zeroTriggerSet`, `activeSpecSet`, `potentialCoeff`,
    `ell2SeqNorm`, `weightedSpecSeq`, `weightedSpecNorm`.
  - Section 2, characteristic-function mode indices (`lines 137–146`): `modeDiff`,
    `modeComplDiff`.
  - Section 3, unweighted vs. weighted norm domination (`lines 227–228`):
    `ell2SeqNorm_le_weightedSpecNorm`, `norm_apply_le_weightedSpecNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Potential space $L_2(0, \pi; \mathbb{C})$ -/

/-- The complex Lebesgue space $L_2(0, \pi; \mathbb{C})$ of Sturm–Liouville potentials on
$(0, \pi)$. -/
abbrev PotentialL2 : Type :=
  MeasureTheory.Lp ℂ 2 (Measure.restrict volume (Ioo (0 : ℝ) Real.pi))

private lemma isFiniteMeasure_Ioo_pi : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) :=
  ⟨by simp⟩

/-- Two functions equal `a.e.` on `(0, π)` agree `a.e.` on `Ι a b` for `a, b ∈ [0, π]`. -/
theorem ae_uIoc_of_ae_Ioo {f g : ℝ → ℂ}
    (hfg : f =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] g) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) :
    ∀ᵐ t ∂volume, t ∈ Ι a b → f t = g t := by
  have hIoo := (ae_restrict_iff' measurableSet_Ioo).mp hfg
  have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
  have hpi : ∀ᵐ t ∂volume, t ≠ Real.pi := by simp [ae_iff]
  filter_upwards [hIoo, h0, hpi] with t ht ht0 htpi hmem
  have hIcc := uIcc_subset_Icc ha hb (Ioc_subset_Icc_self hmem)
  exact ht ⟨lt_of_le_of_ne hIcc.1 ht0.symm, lt_of_le_of_ne hIcc.2 htpi⟩

/-- Every element `q : PotentialL2` satisfies `MemLp` of exponent `2` on `(0, π)`. -/
theorem memLp_potentialL2 (q : PotentialL2) :
    MemLp (q : ℝ → ℂ) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) := Lp.memLp q

/-- Every potential `q : PotentialL2` is Bochner integrable on `(0, π)`. -/
theorem integrableOn_potentialL2 (q : PotentialL2) :
    IntegrableOn (q : ℝ → ℂ) (Ioo (0 : ℝ) Real.pi) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) Real.pi)) := isFiniteMeasure_Ioo_pi
  exact (memLp_potentialL2 q).integrable one_le_two

/-- Every potential `q : PotentialL2` is interval integrable on `0..π`. -/
theorem intervalIntegrable_potentialL2_pi (q : PotentialL2) :
    IntervalIntegrable (q : ℝ → ℂ) volume 0 Real.pi :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr (integrableOn_potentialL2 q)

/-- Every potential `q : PotentialL2` is interval integrable on `a..b` for `a, b ∈ [0, π]`. -/
theorem intervalIntegrable_potentialL2 (q : PotentialL2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) :
    IntervalIntegrable (q : ℝ → ℂ) volume a b :=
  (intervalIntegrable_potentialL2_pi q).mono_set
    (uIcc_of_le Real.pi_pos.le ▸ uIcc_subset_Icc ha hb)

/-- Product of `q : PotentialL2` with a function continuous on `[0, π]` is interval integrable on
`a..b` for `a, b ∈ [0, π]`. -/
theorem intervalIntegrable_potentialL2_mul_continuousOn (q : PotentialL2) {g : ℝ → ℂ} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi)
    (hg : ContinuousOn g (Icc (0 : ℝ) Real.pi)) :
    IntervalIntegrable (fun t ↦ (q : ℝ → ℂ) t * g t) volume a b :=
  (intervalIntegrable_potentialL2 q ha hb).mul_continuousOn (hg.mono (uIcc_subset_Icc ha hb))

/-- Interval integral of `(0 : PotentialL2) * g` on `a..b` vanishes for `a, b ∈ [0, π]`. -/
theorem integral_potentialL2_zero_mul {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) (g : ℝ → ℂ) :
    (∫ t in a..b, ((0 : PotentialL2) : ℝ → ℂ) t * g t) = 0 := by
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_zero ℂ 2 _) ha hb] with t ht hm
  rw [ht hm, Pi.zero_apply, zero_mul]

/-- Additivity of interval integrals `(q₁ + q₂) * g` on `a..b` for `a, b ∈ [0, π]` and continuous
`g`. -/
theorem integral_potentialL2_add_mul (q₁ q₂ : PotentialL2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc (0 : ℝ) Real.pi)) :
    (∫ t in a..b, ((q₁ + q₂ : PotentialL2) : ℝ → ℂ) t * g t) =
      (∫ t in a..b, (q₁ : ℝ → ℂ) t * g t) + ∫ t in a..b, (q₂ : ℝ → ℂ) t * g t := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_potentialL2_mul_continuousOn q₁ ha hb hg)
    (intervalIntegrable_potentialL2_mul_continuousOn q₂ ha hb hg)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_add q₁ q₂) ha hb] with t ht hm
  rw [ht hm, Pi.add_apply, add_mul]

/-- Negation of interval integrals `(-q) * g` on `a..b` for `a, b ∈ [0, π]`. -/
theorem integral_potentialL2_neg_mul (q : PotentialL2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) (g : ℝ → ℂ) :
    (∫ t in a..b, ((-q : PotentialL2) : ℝ → ℂ) t * g t) =
      -∫ t in a..b, (q : ℝ → ℂ) t * g t := by
  rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_neg q) ha hb] with t ht hm
  rw [ht hm, Pi.neg_apply, neg_mul]

/-- Scalar homogeneity of interval integrals `(c • q) * g` on `a..b` for `a, b ∈ [0, π]`. -/
theorem integral_potentialL2_smul_mul (c : ℂ) (q : PotentialL2) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) (hb : b ∈ Icc (0 : ℝ) Real.pi) (g : ℝ → ℂ) :
    (∫ t in a..b, ((c • q : PotentialL2) : ℝ → ℂ) t * g t) =
      c * ∫ t in a..b, (q : ℝ → ℂ) t * g t := by
  rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_smul c q) ha hb] with t ht hm
  rw [ht hm, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Construct an element of `PotentialL2` from a square-integrable function on `(0, π)`. -/
noncomputable def potentialL2OfMemLp (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) : PotentialL2 := hf.toLp f

theorem potentialL2OfMemLp_def (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) :
    potentialL2OfMemLp f hf = hf.toLp f := by rfl

/-- Almost-everywhere representative of `potentialL2OfMemLp f hf` on `(0, π)`. -/
theorem coeFn_potentialL2OfMemLp_ae (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) Real.pi))) :
    (potentialL2OfMemLp f hf : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)] f :=
  hf.coeFn_toLp

/-! ### 2. Trigonometric modes, asymptotic nodes, index sets, and Fourier coefficients -/

/-- Boundary trigonometric mode $\varphi_\alpha(z)$, equal to $\sin z$ for $\alpha = 0$ and
$\cos z$ for $\alpha = 1$. -/
noncomputable def trigMode (α : Fin 2) (z : ℂ) : ℂ :=
  if α = 0 then Complex.sin z else Complex.cos z

theorem trigMode_def (α : Fin 2) (z : ℂ) :
    trigMode α z = if α = 0 then Complex.sin z else Complex.cos z := by rfl

@[simp, grind =] theorem trigMode_zero (z : ℂ) : trigMode 0 z = Complex.sin z := by rfl
@[simp, grind =] theorem trigMode_one (z : ℂ) : trigMode 1 z = Complex.cos z := by rfl

/-- For each `α : Fin 2`, `trigMode α` is entire on `ℂ`. -/
@[fun_prop]
theorem differentiable_trigMode (α : Fin 2) : Differentiable ℂ (trigMode α) := by
  fin_cases α
  · exact Complex.differentiable_sin
  · exact Complex.differentiable_cos

/-- For each `α : Fin 2`, `trigMode α` is continuous on `ℂ`. -/
@[fun_prop]
theorem continuous_trigMode (α : Fin 2) : Continuous (trigMode α) :=
  (differentiable_trigMode α).continuous

/-- Horizontal strip bound `‖trigMode α z‖ ≤ Real.cosh z.im` on `ℂ`. -/
theorem norm_trigMode_le_cosh_im (α : Fin 2) (z : ℂ) : ‖trigMode α z‖ ≤ Real.cosh z.im := by
  fin_cases α
  · simpa using PaperLib.Complex.norm_sin_le_cosh_im z
  · simpa using PaperLib.Complex.norm_cos_le_cosh_im z

/-- Real-axis compatibility of `trigMode α`. -/
theorem trigMode_ofReal (α : Fin 2) (x : ℝ) :
    trigMode α (x : ℂ) = ((if α = 0 then Real.sin x else Real.cos x : ℝ) : ℂ) := by
  fin_cases α <;> simp

/-- On the real axis, `‖trigMode α (x : ℂ)‖ ≤ 1`. -/
theorem norm_trigMode_ofReal_le_one (α : Fin 2) (x : ℝ) : ‖trigMode α (x : ℂ)‖ ≤ 1 := by
  simpa using norm_trigMode_le_cosh_im α (x : ℂ)

/-- Mode index $|\beta - \alpha| \in \{0, 1\}$ for boundary orders $\alpha, \beta \in \{0, 1\}$. -/
def modeDiff (α β : Fin 2) : Fin 2 := if α = β then 0 else 1

theorem modeDiff_def (α β : Fin 2) : modeDiff α β = if α = β then 0 else 1 := by rfl

@[simp, grind =] theorem modeDiff_zero_zero : modeDiff 0 0 = 0 := by rfl
@[simp, grind =] theorem modeDiff_zero_one : modeDiff 0 1 = 1 := by rfl
@[simp, grind =] theorem modeDiff_one_zero : modeDiff 1 0 = 1 := by rfl
@[simp, grind =] theorem modeDiff_one_one : modeDiff 1 1 = 0 := by rfl

/-- Integer value of `modeDiff α β` equals `|((β : ℕ) : ℤ) - ((α : ℕ) : ℤ)|`. -/
theorem coe_modeDiff_eq_abs_sub (α β : Fin 2) :
    ((modeDiff α β : ℕ) : ℤ) = |((β : ℕ) : ℤ) - ((α : ℕ) : ℤ)| := by
  fin_cases α <;> fin_cases β <;> decide

/-- Complementary mode index $1 - |\beta - \alpha| \in \{0, 1\}$. -/
def modeComplDiff (α β : Fin 2) : Fin 2 := if α = β then 1 else 0

theorem modeComplDiff_def (α β : Fin 2) : modeComplDiff α β = if α = β then 1 else 0 := by rfl

@[simp, grind =] theorem modeComplDiff_zero_zero : modeComplDiff 0 0 = 1 := by rfl
@[simp, grind =] theorem modeComplDiff_zero_one : modeComplDiff 0 1 = 0 := by rfl
@[simp, grind =] theorem modeComplDiff_one_zero : modeComplDiff 1 0 = 0 := by rfl
@[simp, grind =] theorem modeComplDiff_one_one : modeComplDiff 1 1 = 1 := by rfl

/-- Integer value of `modeComplDiff α β` equals `1 - |((β : ℕ) : ℤ) - ((α : ℕ) : ℤ)|`. -/
theorem coe_modeComplDiff_eq_one_sub_abs_sub (α β : Fin 2) :
    ((modeComplDiff α β : ℕ) : ℤ) = 1 - |((β : ℕ) : ℤ) - ((α : ℕ) : ℤ)| := by
  fin_cases α <;> fin_cases β <;> decide

/-- Asymptotic root node $z_n = n - (\alpha + \beta)/2$ for $n \in \mathbb{N}_+$ and
$\alpha, \beta \in \{0, 1\}$. -/
noncomputable def asympNode (α β : Fin 2) (n : ℕ+) : ℝ :=
  ((n : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2

theorem asympNode_def (α β : Fin 2) (n : ℕ+) :
    asympNode α β n = ((n : ℕ) : ℝ) - (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2 := by rfl

@[simp, grind =] theorem asympNode_zero_zero (n : ℕ+) : asympNode 0 0 n = ((n : ℕ) : ℝ) := by
  simp [asympNode]

@[simp, grind =] theorem asympNode_zero_one (n : ℕ+) :
    asympNode 0 1 n = ((n : ℕ) : ℝ) - 1 / 2 := by
  simp [asympNode]

@[simp, grind =] theorem asympNode_one_zero (n : ℕ+) :
    asympNode 1 0 n = ((n : ℕ) : ℝ) - 1 / 2 := by
  simp [asympNode]

@[simp, grind =] theorem asympNode_one_one (n : ℕ+) : asympNode 1 1 n = ((n : ℕ) : ℝ) - 1 := by
  rw [asympNode_def]; simp

/-- Every asymptotic node $z_n$ is nonnegative for $n \in \mathbb{N}_+$. -/
theorem asympNode_nonneg (α β : Fin 2) (n : ℕ+) : 0 ≤ asympNode α β n := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hα : ((α : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp α.isLt
  have hβ : ((β : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp β.isLt
  rw [asympNode_def]; linarith

/-- Every asymptotic node $z_n$ satisfies $z_n \le n$. -/
theorem asympNode_le_nat (α β : Fin 2) (n : ℕ+) : asympNode α β n ≤ ((n : ℕ) : ℝ) := by
  rw [asympNode_def]
  have hnonneg : (0 : ℝ) ≤ (((α : ℕ) : ℝ) + ((β : ℕ) : ℝ)) / 2 := by positivity
  linarith

/-- Strict monotonicity of $n \mapsto z_n$ on $\mathbb{N}_+$. -/
theorem asympNode_strictMono (α β : Fin 2) : StrictMono (asympNode α β) := fun m n hmn ↦ by
  have hlt : ((m : ℕ) : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hmn
  rw [asympNode_def, asympNode_def]; linarith

/-- Injectivity of $n \mapsto z_n$ on $\mathbb{N}_+$. -/
theorem asympNode_injective (α β : Fin 2) : Function.Injective (asympNode α β) :=
  (asympNode_strictMono α β).injective

private lemma eq_of_sq_eq_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) :
    u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · nlinarith
  · exact heq
  · nlinarith

/-- Injectivity of squared asymptotic nodes $z_m^2 = z_n^2 \iff m = n$ on $\mathbb{N}_+$. -/
theorem asympNode_sq_injective {α β : Fin 2} {m n : ℕ+} :
    asympNode α β m ^ 2 = asympNode α β n ^ 2 ↔ m = n :=
  ⟨fun hsq ↦ asympNode_injective α β
    (eq_of_sq_eq_of_nonneg (asympNode_nonneg α β m) (asympNode_nonneg α β n) hsq),
    fun h ↦ h ▸ rfl⟩

/-- An asymptotic node $z_n$ vanishes if and only if $\alpha = 1$, $\beta = 1$, and $n = 1$. -/
theorem asympNode_eq_zero_iff {α β : Fin 2} {n : ℕ+} :
    asympNode α β n = 0 ↔ α = 1 ∧ β = 1 ∧ n = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    fin_cases α <;> fin_cases β
    · rw [Fin.zero_eta, asympNode_zero_zero] at h; linarith
    · rw [Fin.zero_eta, Fin.mk_one, asympNode_zero_one] at h; linarith
    · rw [Fin.mk_one, Fin.zero_eta, asympNode_one_zero] at h; linarith
    · rw [Fin.mk_one, asympNode_one_one] at h
      exact ⟨rfl, rfl, PNat.eq (by exact_mod_cast (by linarith : ((n : ℕ) : ℝ) = 1))⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp

/-- Strict positivity characterization of $z_n$: $0 < z_n$ unless $\alpha = \beta = 1$ and
$n = 1$. -/
theorem asympNode_pos_iff {α β : Fin 2} {n : ℕ+} :
    0 < asympNode α β n ↔ ¬ (α = 1 ∧ β = 1 ∧ n = 1) := by
  rw [← asympNode_eq_zero_iff]; exact (asympNode_nonneg α β n).lt_iff_ne'

/-- Uninformative index set $\Omega = \{n \in \mathbb{N}_+ : \varphi_\alpha(a z_n) = 0\}$. -/
def zeroTriggerSet (a : ℝ) (α β : Fin 2) : Set ℕ+ :=
  {n : ℕ+ | trigMode α ((a * asympNode α β n : ℝ) : ℂ) = 0}

theorem zeroTriggerSet_def (a : ℝ) (α β : Fin 2) :
    zeroTriggerSet a α β = {n : ℕ+ | trigMode α ((a * asympNode α β n : ℝ) : ℂ) = 0} := by rfl

@[simp, grind =] theorem mem_zeroTriggerSet_iff {a : ℝ} {α β : Fin 2} {n : ℕ+} :
    n ∈ zeroTriggerSet a α β ↔ trigMode α ((a * asympNode α β n : ℝ) : ℂ) = 0 := by rfl

/-- Active spectral index set $\overline{\Omega} = \mathbb{N}_+ \setminus \Omega$. -/
def activeSpecSet (a : ℝ) (α β : Fin 2) : Set ℕ+ := (zeroTriggerSet a α β)ᶜ

theorem activeSpecSet_def (a : ℝ) (α β : Fin 2) :
    activeSpecSet a α β = (zeroTriggerSet a α β)ᶜ := by rfl

@[simp, grind =] theorem mem_activeSpecSet_iff {a : ℝ} {α β : Fin 2} {n : ℕ+} :
    n ∈ activeSpecSet a α β ↔ trigMode α ((a * asympNode α β n : ℝ) : ℂ) ≠ 0 := by rfl

/-- For every active index $n \in \overline{\Omega}$, $\varphi_\alpha(a z_n) \ne 0$. -/
theorem trigMode_ne_zero_of_mem_activeSpecSet {a : ℝ} {α β : Fin 2} (n : activeSpecSet a α β) :
    trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ) ≠ 0 := mem_activeSpecSet_iff.mp n.2

/-- Potential Fourier coefficient $\xi_n = \int_0^\pi q(t)\,\varphi_\alpha(z_n t)\,dt$. -/
noncomputable def potentialCoeff (q : PotentialL2) (α β : Fin 2) (n : ℕ+) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ)

theorem potentialCoeff_def (q : PotentialL2) (α β : Fin 2) (n : ℕ+) :
    potentialCoeff q α β n =
      ∫ t in (0 : ℝ)..Real.pi, (q : ℝ → ℂ) t * trigMode α ((asympNode α β n * t : ℝ) : ℂ) := by
  rfl

@[simp] theorem potentialCoeff_zero (α β : Fin 2) (n : ℕ+) : potentialCoeff 0 α β n = 0 :=
  integral_potentialL2_zero_mul (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) _

@[simp] theorem potentialCoeff_add (q₁ q₂ : PotentialL2) (α β : Fin 2) (n : ℕ+) :
    potentialCoeff (q₁ + q₂) α β n = potentialCoeff q₁ α β n + potentialCoeff q₂ α β n :=
  integral_potentialL2_add_mul q₁ q₂ (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le)
    ((by fun_prop : Continuous fun t : ℝ ↦
      trigMode α ((asympNode α β n * t : ℝ) : ℂ)).continuousOn)

@[simp] theorem potentialCoeff_neg (q : PotentialL2) (α β : Fin 2) (n : ℕ+) :
    potentialCoeff (-q) α β n = -potentialCoeff q α β n :=
  integral_potentialL2_neg_mul q (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) _

@[simp] theorem potentialCoeff_sub (q₁ q₂ : PotentialL2) (α β : Fin 2) (n : ℕ+) :
    potentialCoeff (q₁ - q₂) α β n = potentialCoeff q₁ α β n - potentialCoeff q₂ α β n := by
  rw [sub_eq_add_neg, potentialCoeff_add, potentialCoeff_neg, ← sub_eq_add_neg]

@[simp] theorem potentialCoeff_smul (c : ℂ) (q : PotentialL2) (α β : Fin 2) (n : ℕ+) :
    potentialCoeff (c • q) α β n = c * potentialCoeff q α β n :=
  integral_potentialL2_smul_mul c q (left_mem_Icc.mpr Real.pi_pos.le)
    (right_mem_Icc.mpr Real.pi_pos.le) _

/-! ### 3. Sequence $\ell_2$ and weighted $\|\cdot\|_{\mathbf{a}}$ norms -/

/-- Guarded $\ell_2$ norm of a complex sequence $x : \iota \to \mathbb{C}$, equal to the norm in
`lp (fun _ : ι ↦ ℂ) 2` when `Memℓp x 2` holds and `0` otherwise. -/
noncomputable def ell2SeqNorm {ι : Type*} (x : ι → ℂ) : ℝ :=
  @dite ℝ (Memℓp x 2) (Classical.propDecidable _)
    (fun hx ↦ ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)‖) (fun _ ↦ 0)

theorem ell2SeqNorm_def {ι : Type*} (x : ι → ℂ) :
    ell2SeqNorm x =
      @dite ℝ (Memℓp x 2) (Classical.propDecidable _)
        (fun hx ↦ ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)‖) (fun _ ↦ 0) := by rfl

@[simp] theorem ell2SeqNorm_eq_norm_toLp {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2) :
    ell2SeqNorm x = ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ := by classical simp [ell2SeqNorm, hx]

/-- Outside $\ell_2$, `ell2SeqNorm` defaults to `0`. -/
theorem ell2SeqNorm_of_not_memℓp {ι : Type*} {x : ι → ℂ} (hx : ¬ Memℓp x 2) :
    ell2SeqNorm x = 0 := by classical simp [ell2SeqNorm, hx]

/-- Nonnegativity of `ell2SeqNorm x`. -/
theorem ell2SeqNorm_nonneg {ι : Type*} (x : ι → ℂ) : 0 ≤ ell2SeqNorm x := by
  by_cases hx : Memℓp x 2
  · rw [ell2SeqNorm_eq_norm_toLp hx]; exact norm_nonneg _
  · rw [ell2SeqNorm_of_not_memℓp hx]

@[simp] theorem ell2SeqNorm_zero {ι : Type*} : ell2SeqNorm (0 : ι → ℂ) = 0 := by
  rw [ell2SeqNorm_eq_norm_toLp zero_memℓp]; exact lp.norm_zero

@[simp] theorem ell2SeqNorm_neg {ι : Type*} (x : ι → ℂ) : ell2SeqNorm (-x) = ell2SeqNorm x := by
  by_cases hx : Memℓp x 2
  · rw [ell2SeqNorm_eq_norm_toLp hx.neg, ell2SeqNorm_eq_norm_toLp hx]
    exact lp.norm_neg (f := (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2))
  · have hnx : ¬ Memℓp (-x) 2 := by rwa [Memℓp.neg_iff]
    rw [ell2SeqNorm_of_not_memℓp hnx, ell2SeqNorm_of_not_memℓp hx]

/-- Symmetry of distance `ell2SeqNorm (x - y) = ell2SeqNorm (y - x)`. -/
theorem ell2SeqNorm_sub_comm {ι : Type*} (x y : ι → ℂ) :
    ell2SeqNorm (x - y) = ell2SeqNorm (y - x) := by rw [← neg_sub y x, ell2SeqNorm_neg]

/-- Homogeneous scaling `ell2SeqNorm (fun i ↦ c * x i) = ‖c‖ * ell2SeqNorm x`. -/
theorem ell2SeqNorm_const_mul {ι : Type*} (c : ℂ) (x : ι → ℂ) :
    ell2SeqNorm (fun i ↦ c * x i) = ‖c‖ * ell2SeqNorm x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun i : ι ↦ (0 : ℂ) * x i) = 0 := funext fun i ↦ zero_mul (x i)
    rw [h0, ell2SeqNorm_zero, norm_zero, zero_mul]
  · by_cases hx : Memℓp x 2
    · have hcx : Memℓp (c • x) 2 := hx.const_smul c
      change ell2SeqNorm (c • x) = ‖c‖ * ell2SeqNorm x
      rw [ell2SeqNorm_eq_norm_toLp hcx, ell2SeqNorm_eq_norm_toLp hx]
      exact lp.norm_const_smul two_ne_zero (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)
    · have hncx : ¬ Memℓp (fun i ↦ c * x i) 2 := fun hcx ↦ hx <| by
        have h := hcx.const_smul c⁻¹
        have heq : c⁻¹ • (fun i ↦ c * x i) = x := funext fun i ↦ inv_mul_cancel_left₀ hc (x i)
        rwa [heq] at h
      rw [ell2SeqNorm_of_not_memℓp hncx, ell2SeqNorm_of_not_memℓp hx, mul_zero]

/-- Minkowski triangle inequality for `ell2SeqNorm` on sequences in $\ell_2$. -/
theorem ell2SeqNorm_add_le {ι : Type*} {x y : ι → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ell2SeqNorm (x + y) ≤ ell2SeqNorm x + ell2SeqNorm y := by
  rw [ell2SeqNorm_eq_norm_toLp (hx.add hy), ell2SeqNorm_eq_norm_toLp hx,
    ell2SeqNorm_eq_norm_toLp hy]
  exact norm_add_le (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2) ⟨y, hy⟩

/-- Triangle inequality for differences in `ell2SeqNorm` on sequences in $\ell_2$. -/
theorem ell2SeqNorm_sub_le {ι : Type*} {x y : ι → ℂ} (hx : Memℓp x 2) (hy : Memℓp y 2) :
    ell2SeqNorm (x - y) ≤ ell2SeqNorm x + ell2SeqNorm y := by
  rw [ell2SeqNorm_eq_norm_toLp (hx.sub hy), ell2SeqNorm_eq_norm_toLp hx,
    ell2SeqNorm_eq_norm_toLp hy]
  exact norm_sub_le (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2) ⟨y, hy⟩

/-- Pointwise coordinate bound `‖x i‖ ≤ ell2SeqNorm x` for `x ∈ ℓ_2`. -/
theorem norm_apply_le_ell2SeqNorm {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2) (i : ι) :
    ‖x i‖ ≤ ell2SeqNorm x := by
  rw [ell2SeqNorm_eq_norm_toLp hx]
  exact lp.norm_apply_le_norm two_ne_zero (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2) i

/-- Pointwise norm domination preserves `Memℓp · 2`. -/
theorem memℓp_of_forall_norm_le {ι : Type*} {x y : ι → ℂ} (hy : Memℓp y 2)
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : Memℓp x 2 := hy.mono' h

/-- Pointwise norm domination gives `ell2SeqNorm x ≤ ell2SeqNorm y` when `Memℓp y 2`. -/
theorem ell2SeqNorm_le_of_forall_norm_le {ι : Type*} {x y : ι → ℂ} (hy : Memℓp y 2)
    (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : ell2SeqNorm x ≤ ell2SeqNorm y := by
  have hx := memℓp_of_forall_norm_le hy h
  rw [ell2SeqNorm_eq_norm_toLp hx, ell2SeqNorm_eq_norm_toLp hy]
  exact lp.norm_mono two_ne_zero h

/-- Pointwise norm equality implies equality of `ell2SeqNorm`. -/
theorem ell2SeqNorm_congr_norm {ι : Type*} {x y : ι → ℂ} (h : ∀ i, ‖x i‖ = ‖y i‖) :
    ell2SeqNorm x = ell2SeqNorm y := by
  by_cases hy : Memℓp y 2
  · have hx : Memℓp x 2 := memℓp_of_forall_norm_le hy fun i ↦ (h i).le
    exact le_antisymm (ell2SeqNorm_le_of_forall_norm_le hy fun i ↦ (h i).le)
      (ell2SeqNorm_le_of_forall_norm_le hx fun i ↦ (h i).symm.le)
  · have hx : ¬ Memℓp x 2 := fun hx' ↦ hy (memℓp_of_forall_norm_le hx' fun i ↦ (h i).symm.le)
    rw [ell2SeqNorm_of_not_memℓp hx, ell2SeqNorm_of_not_memℓp hy]

/-- Squared $\ell_2$ norm equals the series of squared moduli when `Memℓp x 2`. -/
theorem ell2SeqNorm_sq_eq_tsum {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2) :
    ell2SeqNorm x ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  rw [ell2SeqNorm_eq_norm_toLp hx]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  simpa using lp.norm_rpow_eq_tsum hp (⟨x, hx⟩ : lp (fun _ : ι ↦ ℂ) 2)

/-- Restriction of an $\ell_2$ sequence to any subset $S$ remains in $\ell_2$. -/
theorem memℓp_subtype {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2) (S : Set ι) :
    Memℓp (fun n : S ↦ x n.1) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr ((hx.summable hp).comp_injective Subtype.val_injective)

private lemma ell2SeqNorm_sq_eq_add_compl_sq {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2)
    (S : Set ι) :
    ell2SeqNorm x ^ 2 =
      ell2SeqNorm (fun n : S ↦ x n.1) ^ 2 + ell2SeqNorm (fun n : ↥Sᶜ ↦ x n.1) ^ 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun i : ι ↦ ‖x i‖ ^ 2) := by simpa using hx.summable hp
  rw [ell2SeqNorm_sq_eq_tsum hx, ell2SeqNorm_sq_eq_tsum (memℓp_subtype hx S),
    ell2SeqNorm_sq_eq_tsum (memℓp_subtype hx Sᶜ)]
  exact (Summable.tsum_subtype_add_tsum_subtype_compl hsum S).symm

/-- Subadditivity of `ell2SeqNorm` across a subset $S$ and its complement $S^c$. -/
theorem ell2SeqNorm_le_add_compl {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2) (S : Set ι) :
    ell2SeqNorm x ≤ ell2SeqNorm (fun n : S ↦ x n.1) + ell2SeqNorm (fun n : ↥Sᶜ ↦ x n.1) := by
  have hA := ell2SeqNorm_nonneg (fun n : S ↦ x n.1)
  have hB := ell2SeqNorm_nonneg (fun n : ↥Sᶜ ↦ x n.1)
  refine le_of_sq_le_sq ?_ (add_nonneg hA hB)
  rw [ell2SeqNorm_sq_eq_add_compl_sq hx S]; nlinarith

/-- If $x \in \ell_2$ vanishes on $S$, its $\ell_2$ norm coincides with the $\ell_2$ norm of its
restriction to $S^c$. -/
theorem ell2SeqNorm_eq_subtype_compl_of_zero_on {ι : Type*} {x : ι → ℂ} (hx : Memℓp x 2)
    {S : Set ι} (h0 : ∀ n ∈ S, x n = 0) :
    ell2SeqNorm x = ell2SeqNorm (fun n : ↥Sᶜ ↦ x n.1) := by
  have hS0 : (fun n : S ↦ x n.1) = 0 := funext fun n ↦ h0 n.1 n.2
  have hsq := ell2SeqNorm_sq_eq_add_compl_sq hx S
  rw [hS0, ell2SeqNorm_zero] at hsq
  exact eq_of_sq_eq_of_nonneg (ell2SeqNorm_nonneg _) (ell2SeqNorm_nonneg _) (by linarith)

/-- Weighted active spectral sequence
$\{x_n\,\varphi_\alpha(a z_n)^{-1}\}_{n \in \overline{\Omega}}$. -/
noncomputable def weightedSpecSeq (a : ℝ) (α β : Fin 2) (x : activeSpecSet a α β → ℂ)
    (n : activeSpecSet a α β) : ℂ :=
  x n / trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)

theorem weightedSpecSeq_def (a : ℝ) (α β : Fin 2) (x : activeSpecSet a α β → ℂ) :
    weightedSpecSeq a α β x =
      fun n ↦ x n / trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem weightedSpecSeq_apply (a : ℝ) (α β : Fin 2)
    (x : activeSpecSet a α β → ℂ) (n : activeSpecSet a α β) :
    weightedSpecSeq a α β x n = x n / trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ) := by rfl

/-- Weighted active spectral norm
$\|\{x_n\}_{n \in \overline{\Omega}}\|_{\mathbf{a}} =
\|\{x_n\,\varphi_\alpha(a z_n)^{-1}\}_{n \in \overline{\Omega}}\|_{\ell_2}$. -/
noncomputable def weightedSpecNorm (a : ℝ) (α β : Fin 2) (x : activeSpecSet a α β → ℂ) : ℝ :=
  ell2SeqNorm (weightedSpecSeq a α β x)

theorem weightedSpecNorm_def (a : ℝ) (α β : Fin 2) (x : activeSpecSet a α β → ℂ) :
    weightedSpecNorm a α β x = ell2SeqNorm (weightedSpecSeq a α β x) := by rfl

/-- Nonnegativity of `weightedSpecNorm`. -/
theorem weightedSpecNorm_nonneg (a : ℝ) (α β : Fin 2) (x : activeSpecSet a α β → ℂ) :
    0 ≤ weightedSpecNorm a α β x := ell2SeqNorm_nonneg _

@[simp] theorem weightedSpecNorm_zero (a : ℝ) (α β : Fin 2) : weightedSpecNorm a α β 0 = 0 := by
  have h0 : weightedSpecSeq a α β 0 = 0 := by ext n; simp
  rw [weightedSpecNorm_def, h0, ell2SeqNorm_zero]

/-- Symmetry of distance in `weightedSpecNorm`. -/
theorem weightedSpecNorm_sub_comm (a : ℝ) (α β : Fin 2) (x y : activeSpecSet a α β → ℂ) :
    weightedSpecNorm a α β (x - y) = weightedSpecNorm a α β (y - x) := by
  have h1 : weightedSpecSeq a α β (x - y) =
      weightedSpecSeq a α β x - weightedSpecSeq a α β y := by ext n; simp [sub_div]
  have h2 : weightedSpecSeq a α β (y - x) =
      weightedSpecSeq a α β y - weightedSpecSeq a α β x := by ext n; simp [sub_div]
  rw [weightedSpecNorm_def, weightedSpecNorm_def, h1, h2, ell2SeqNorm_sub_comm]

/-- Triangle inequality for `weightedSpecNorm` on weighted-$\ell_2$ sequences. -/
theorem weightedSpecNorm_add_le {a : ℝ} {α β : Fin 2} {x y : activeSpecSet a α β → ℂ}
    (hx : Memℓp (weightedSpecSeq a α β x) 2) (hy : Memℓp (weightedSpecSeq a α β y) 2) :
    weightedSpecNorm a α β (x + y) ≤ weightedSpecNorm a α β x + weightedSpecNorm a α β y := by
  have hadd : weightedSpecSeq a α β (x + y) =
      weightedSpecSeq a α β x + weightedSpecSeq a α β y := by ext n; simp [add_div]
  rw [weightedSpecNorm_def, hadd]; exact ell2SeqNorm_add_le hx hy

/-- Difference triangle inequality for `weightedSpecNorm` on weighted-$\ell_2$ sequences. -/
theorem weightedSpecNorm_sub_le {a : ℝ} {α β : Fin 2} {x y : activeSpecSet a α β → ℂ}
    (hx : Memℓp (weightedSpecSeq a α β x) 2) (hy : Memℓp (weightedSpecSeq a α β y) 2) :
    weightedSpecNorm a α β (x - y) ≤ weightedSpecNorm a α β x + weightedSpecNorm a α β y := by
  have hsub : weightedSpecSeq a α β (x - y) =
      weightedSpecSeq a α β x - weightedSpecSeq a α β y := by ext n; simp [sub_div]
  rw [weightedSpecNorm_def, hsub]; exact ell2SeqNorm_sub_le hx hy

private lemma norm_le_norm_weightedSpecSeq {a : ℝ} {α β : Fin 2} (x : activeSpecSet a α β → ℂ)
    (n : activeSpecSet a α β) : ‖x n‖ ≤ ‖weightedSpecSeq a α β x n‖ := by
  have hne := trigMode_ne_zero_of_mem_activeSpecSet n
  have hle1 := norm_trigMode_ofReal_le_one α (a * asympNode α β n.1)
  have hmul : x n =
      weightedSpecSeq a α β x n * trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ) := by
    rw [weightedSpecSeq_apply, div_mul_cancel₀ _ hne]
  calc ‖x n‖ = ‖weightedSpecSeq a α β x n‖ *
          ‖trigMode α ((a * asympNode α β n.1 : ℝ) : ℂ)‖ := by rw [hmul, norm_mul]
    _ ≤ ‖weightedSpecSeq a α β x n‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
    _ = ‖weightedSpecSeq a α β x n‖ := mul_one _

/-- If `weightedSpecSeq a α β x` belongs to $\ell_2$, then `x` itself belongs to $\ell_2$. -/
theorem memℓp_of_memℓp_weightedSpecSeq {a : ℝ} {α β : Fin 2} {x : activeSpecSet a α β → ℂ}
    (hw : Memℓp (weightedSpecSeq a α β x) 2) : Memℓp x 2 :=
  memℓp_of_forall_norm_le hw (norm_le_norm_weightedSpecSeq x)

/-- Dominance of the unweighted $\ell_2$ norm by the weighted norm
$\|\{x_n\}_{n \in \overline{\Omega}}\|_{\ell_2} \le
\|\{x_n\}_{n \in \overline{\Omega}}\|_{\mathbf{a}}$ whenever `Memℓp (weightedSpecSeq a α β x) 2`.
-/
theorem ell2SeqNorm_le_weightedSpecNorm {a : ℝ} {α β : Fin 2} {x : activeSpecSet a α β → ℂ}
    (hw : Memℓp (weightedSpecSeq a α β x) 2) : ell2SeqNorm x ≤ weightedSpecNorm a α β x :=
  ell2SeqNorm_le_of_forall_norm_le hw (norm_le_norm_weightedSpecSeq x)

/-- Pointwise coordinate bound `‖x n‖ ≤ weightedSpecNorm a α β x` for $n \in \overline{\Omega}$
whenever `Memℓp (weightedSpecSeq a α β x) 2`. -/
theorem norm_apply_le_weightedSpecNorm {a : ℝ} {α β : Fin 2} {x : activeSpecSet a α β → ℂ}
    (hw : Memℓp (weightedSpecSeq a α β x) 2) (n : activeSpecSet a α β) :
    ‖x n‖ ≤ weightedSpecNorm a α β x :=
  (norm_apply_le_ell2SeqNorm (memℓp_of_memℓp_weightedSpecSeq hw) n).trans
    (ell2SeqNorm_le_weightedSpecNorm hw)

/-- Extension from $\overline{\Omega}$ to $\mathbb{N}_+$ for sequences vanishing on $\Omega$ with
weighted $\ell_2$ bound on $\overline{\Omega}$. -/
theorem memℓp_of_zero_on_zeroTriggerSet {a : ℝ} {α β : Fin 2} {x : ℕ+ → ℂ}
    (h0 : ∀ n ∈ zeroTriggerSet a α β, x n = 0)
    (hw : Memℓp (weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦ x n.1)) 2) :
    Memℓp x 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hact : Summable ((fun n : ℕ+ ↦ ‖x n‖ ^ 2) ∘ Subtype.val : activeSpecSet a α β → ℝ) := by
    simpa [Function.comp_def] using (memℓp_of_memℓp_weightedSpecSeq hw).summable hp
  have hzero : Summable ((fun n : ℕ+ ↦ ‖x n‖ ^ 2) ∘ Subtype.val : zeroTriggerSet a α β → ℝ) := by
    rw [show ((fun n : ℕ+ ↦ ‖x n‖ ^ 2) ∘ Subtype.val : zeroTriggerSet a α β → ℝ) = 0 from
      funext fun n ↦ by simp [h0 n.1 n.2] ]
    exact summable_zero
  exact (memℓp_gen_iff hp).mpr <| by simpa using hzero.summable_compl_iff.mp hact

/-- Full $\ell_2$ norm on $\mathbb{N}_+$ bounded by active weighted norm for sequences vanishing on
$\Omega$. -/
theorem ell2SeqNorm_le_weightedSpecNorm_of_zero_on {a : ℝ} {α β : Fin 2} {x : ℕ+ → ℂ}
    (h0 : ∀ n ∈ zeroTriggerSet a α β, x n = 0)
    (hw : Memℓp (weightedSpecSeq a α β (fun n : activeSpecSet a α β ↦ x n.1)) 2) :
    ell2SeqNorm x ≤ weightedSpecNorm a α β (fun n : activeSpecSet a α β ↦ x n.1) := by
  rw [ell2SeqNorm_eq_subtype_compl_of_zero_on (memℓp_of_zero_on_zeroTriggerSet h0 hw) h0]
  exact ell2SeqNorm_le_weightedSpecNorm hw

end Papers.arxiv_2304_02090
end
