module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradipta Bandyopadhyay, Deepak Gothwal,
   "The generalised (uniform) Mazur Intersection Property", arXiv:2301.01974,
   https://arxiv.org/abs/2301.01974v1, DOI: https://doi.org/10.1016/j.jmaa.2023.127001. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2301_01974.ConeDensity

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Vanderwerff's $\mathcal{W}$-MIP Counterexample Space

This module constructs an explicit equivalent renorming `VanderwerffSpace` of $\ell^1(\mathbb{N})$
under standard Lean axioms that has the $\mathcal{W}$-Mazur intersection property (and hence the
$\mathcal{K}$-MIP) while failing the strong $\mathcal{K}$-Mazur intersection property (and hence
failing both the strong $\mathcal{W}$-MIP and the classical MIP).

## Main declarations

- `vanderwerffTailNorm`, `vanderwerffDualNorm`, `vanderwerffDualBall`
- `VanderwerffSpace`, `vanderwerffSpaceEquiv`, `vanderwerffDualEquiv`
- `not_hasStrongCMIP_compactSubsets_vanderwerffSpace`, `not_hasCMIP_boundedSubsets_vanderwerffSpace`
- `weakCompactSubsets_vanderwerffSpace_eq_compactSubsets`,
  `hasCMIP_compactSubsets_vanderwerffSpace`, `hasCMIP_weakCompactSubsets_vanderwerffSpace`
- `exists_banach_hasCMIP_weakCompact_and_not_hasStrongCMIP_compact`,
  `exists_banach_hasCMIP_compact_and_not_hasStrongCMIP_compact`,
  `exists_banach_hasCMIP_weakCompact_and_not_hasCMIP_bounded`

## Source correspondence

- `main.tex` (`arXiv:2301.01974v1`): Section 5 (,
  lines 610–620), non-implications $\mathcal{K}\text{-MIP} \not\Rightarrow
  \text{strong }\mathcal{K}\text{-MIP}$, $\mathcal{W}\text{-MIP} \not\Rightarrow
  \text{strong }\mathcal{K}\text{-MIP}$, and $\mathcal{W}\text{-MIP} \not\Rightarrow \text{MIP}$
  (citing Vanderwerff, Theorem 2.6).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2301_01974

/-! ### Step 1: Tail Seminorm and Variational Dual Norm on $(\ell^1(\mathbb{N}))^*$ -/

section DualBall

private abbrev LpOne : Type := lp (fun _ : ℕ ↦ ℝ) 1
private noncomputable def basisVec (n : ℕ) : LpOne := lp.single 1 n (1 : ℝ)
private noncomputable def coordCLM (n : ℕ) : StrongDual ℝ LpOne :=
  lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n

private lemma norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  simp [basisVec, lp.norm_single (E := fun _ : ℕ ↦ ℝ) zero_lt_one]

private lemma abs_apply_basisVec_le (f : StrongDual ℝ LpOne) (n : ℕ) :
    |f (basisVec n)| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, norm_basisVec] using f.le_opNorm (basisVec n)

private lemma coordCLM_basisVec_self (n : ℕ) : coordCLM n (basisVec n) = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)

private lemma coordCLM_basisVec_ne {m n : ℕ} (hmn : n ≠ m) : coordCLM n (basisVec m) = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 m (1 : ℝ) hmn

private noncomputable def tailSupSq (f : StrongDual ℝ LpOne) : ℝ :=
  ⨆ n : ℕ, (f (basisVec (n + 1))) ^ 2
private noncomputable def tailSeriesSq (f : StrongDual ℝ LpOne) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (basisVec (n + 1))) ^ 2
private noncomputable def tailApprox (m N : ℕ) (f : StrongDual ℝ LpOne) : ℝ :=
  Real.sqrt ((f (basisVec (m + 1))) ^ 2 +
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f (basisVec (k + 1))) ^ 2)

/-- Tail seminorm on $(\ell^1(\mathbb{N}))^*$ combining the supremum and weighted $\ell^2$ sum of
coordinates $n \ge 1$. -/
noncomputable def vanderwerffTailNorm (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) : ℝ :=
  Real.sqrt ((⨆ n : ℕ, (f (lp.single 1 (n + 1) (1 : ℝ))) ^ 2) +
    ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (lp.single 1 (n + 1) (1 : ℝ))) ^ 2)

theorem vanderwerffTailNorm_def (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffTailNorm f =
      Real.sqrt ((⨆ n : ℕ, (f (lp.single 1 (n + 1) (1 : ℝ))) ^ 2) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (f (lp.single 1 (n + 1) (1 : ℝ))) ^ 2) := by rfl

private lemma vanderwerffTailNorm_eq (f : StrongDual ℝ LpOne) :
    vanderwerffTailNorm f = Real.sqrt (tailSupSq f + tailSeriesSq f) := rfl

private lemma sq_apply_basisVec_le (f : StrongDual ℝ LpOne) (n : ℕ) :
    (f (basisVec n)) ^ 2 ≤ ‖f‖ ^ 2 :=
  sq_le_sq.mpr ((abs_apply_basisVec_le f n).trans_eq (abs_of_nonneg (norm_nonneg f)).symm)

private lemma bddAbove_tailSupSq (f : StrongDual ℝ LpOne) :
    BddAbove (Set.range fun n : ℕ ↦ (f (basisVec (n + 1))) ^ 2) := by
  refine ⟨‖f‖ ^ 2, ?_⟩; rintro _ ⟨n, rfl⟩; exact sq_apply_basisVec_le f (n + 1)

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h, tsum_mul_left, tsum_geometric_two]; norm_num

private lemma summable_tailSeriesSq (f : StrongDual ℝ LpOne) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (f (basisVec (n + 1))) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (sq_apply_basisVec_le f (n + 1)) (by positivity))
    (summable_half_pow_succ.mul_right (‖f‖ ^ 2))

private lemma tailSupSq_nonneg (f : StrongDual ℝ LpOne) : 0 ≤ tailSupSq f :=
  le_ciSup_of_le (bddAbove_tailSupSq f) 0 (sq_nonneg _)
private lemma tailSeriesSq_nonneg (f : StrongDual ℝ LpOne) : 0 ≤ tailSeriesSq f :=
  tsum_nonneg fun _ ↦ by positivity

/-- The tail seminorm `vanderwerffTailNorm` is nonnegative. -/
theorem vanderwerffTailNorm_nonneg (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    0 ≤ vanderwerffTailNorm f := Real.sqrt_nonneg _

private lemma sq_vanderwerffTailNorm (f : StrongDual ℝ LpOne) :
    vanderwerffTailNorm f ^ 2 = tailSupSq f + tailSeriesSq f :=
  Real.sq_sqrt (add_nonneg (tailSupSq_nonneg f) (tailSeriesSq_nonneg f))

private lemma vanderwerffTailNorm_le_iff_forall_tailApprox {f : StrongDual ℝ LpOne} {C : ℝ}
    (hC : 0 ≤ C) : vanderwerffTailNorm f ≤ C ↔ ∀ m N : ℕ, tailApprox m N f ≤ C := by
  rw [vanderwerffTailNorm_eq]
  refine ⟨fun h m N ↦ (Real.sqrt_le_sqrt (add_le_add (le_ciSup (bddAbove_tailSupSq f) m)
    ((summable_tailSeriesSq f).sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))).trans h,
    fun h ↦ (Real.sqrt_le_iff.mpr ⟨hC, ?_⟩)⟩
  have hlim : ∀ m : ℕ, (f (basisVec (m + 1))) ^ 2 ≤ C ^ 2 - tailSeriesSq f := fun m ↦ by
    have ht : Tendsto (fun N : ℕ ↦ (f (basisVec (m + 1))) ^ 2 +
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (f (basisVec (k + 1))) ^ 2) atTop
        (𝓝 ((f (basisVec (m + 1))) ^ 2 + tailSeriesSq f)) :=
      tendsto_const_nhds.add (summable_tailSeriesSq f).hasSum.tendsto_sum_nat
    linarith [le_of_tendsto ht (Filter.Eventually.of_forall fun N ↦
      (Real.sqrt_le_iff.mp (h m N)).2)]
  have hsup : tailSupSq f ≤ C ^ 2 - tailSeriesSq f := ciSup_le hlim
  linarith

private lemma tailApprox_eq_sqrt_sum (m N : ℕ) (f : StrongDual ℝ LpOne) :
    tailApprox m N f = Real.sqrt (∑ j ∈ Finset.range (N + 1),
      (Nat.casesOn (motive := fun _ ↦ ℝ) j (f (basisVec (m + 1)))
        (fun k ↦ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1)) * f (basisVec (k + 1)))) ^ 2) := by
  rw [tailApprox, Finset.sum_range_succ', add_comm]; congr 1
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) rfl
  dsimp; rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Triangle inequality for `vanderwerffTailNorm`. -/
theorem vanderwerffTailNorm_add_le (f g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffTailNorm (f + g) ≤ vanderwerffTailNorm f + vanderwerffTailNorm g := by
  rw [vanderwerffTailNorm_le_iff_forall_tailApprox
    (add_nonneg (vanderwerffTailNorm_nonneg f) (vanderwerffTailNorm_nonneg g))]
  intro m N
  let u : ℕ → ℝ := fun j ↦ Nat.casesOn (motive := fun _ ↦ ℝ) j (f (basisVec (m + 1)))
    (fun k ↦ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1)) * f (basisVec (k + 1)))
  let w : ℕ → ℝ := fun j ↦ Nat.casesOn (motive := fun _ ↦ ℝ) j (g (basisVec (m + 1)))
    (fun k ↦ Real.sqrt ((1 / 2 : ℝ) ^ (k + 1)) * g (basisVec (k + 1)))
  have hfg : tailApprox m N (f + g) =
      Real.sqrt (∑ j ∈ Finset.range (N + 1), (u j + w j) ^ 2) := by
    rw [tailApprox_eq_sqrt_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases j <;> simp [u, w, add_apply, mul_add]
  have hu : 0 ≤ ∑ j ∈ Finset.range (N + 1), u j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : 0 ≤ ∑ j ∈ Finset.range (N + 1), w j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmink : Real.sqrt (∑ j ∈ Finset.range (N + 1), (u j + w j) ^ 2) ≤
      Real.sqrt (∑ j ∈ Finset.range (N + 1), u j ^ 2) +
        Real.sqrt (∑ j ∈ Finset.range (N + 1), w j ^ 2) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hexp : ∑ j ∈ Finset.range (N + 1), (u j + w j) ^ 2 =
        (∑ j ∈ Finset.range (N + 1), u j ^ 2) + (∑ j ∈ Finset.range (N + 1), w j ^ 2) +
          2 * ∑ j ∈ Finset.range (N + 1), u j * w j := by
      simp only [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
    rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw, hexp]
    linarith [Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (N + 1)) u w]
  have huf := tailApprox_eq_sqrt_sum m N f ▸
    (vanderwerffTailNorm_le_iff_forall_tailApprox (vanderwerffTailNorm_nonneg f)).mp le_rfl m N
  have hwg := tailApprox_eq_sqrt_sum m N g ▸
    (vanderwerffTailNorm_le_iff_forall_tailApprox (vanderwerffTailNorm_nonneg g)).mp le_rfl m N
  linarith [hfg]

/-- Absolute homogeneity of `vanderwerffTailNorm`. -/
theorem vanderwerffTailNorm_smul (c : ℝ) (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffTailNorm (c • f) = |c| * vanderwerffTailNorm f := by
  have hsup : tailSupSq (c • f) = c ^ 2 * tailSupSq f := by
    rw [tailSupSq, tailSupSq]; simp_rw [smul_apply, smul_eq_mul, mul_pow]
    exact (Real.mul_iSup_of_nonneg (sq_nonneg c) _).symm
  have hser : tailSeriesSq (c • f) = c ^ 2 * tailSeriesSq f := by
    have hterm : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ((c • f) (basisVec (n + 1))) ^ 2) =
        fun n : ℕ ↦ c ^ 2 * ((1 / 2 : ℝ) ^ (n + 1) * (f (basisVec (n + 1))) ^ 2) := by
      ext n; simp; ring
    rw [tailSeriesSq, hterm, tsum_mul_left]; rfl
  rw [vanderwerffTailNorm_eq, vanderwerffTailNorm_eq, hsup, hser, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma abs_apply_succ_le_vanderwerffTailNorm (f : StrongDual ℝ LpOne) (n : ℕ) :
    |f (basisVec (n + 1))| ≤ vanderwerffTailNorm f := by
  rw [← Real.sqrt_sq_eq_abs, vanderwerffTailNorm_eq]
  have hle : (f (basisVec (n + 1))) ^ 2 ≤ tailSupSq f := le_ciSup (bddAbove_tailSupSq f) n
  exact Real.sqrt_le_sqrt (by linarith [tailSeriesSq_nonneg f])

private lemma vanderwerffTailNorm_le_sqrt_two_mul_norm (f : StrongDual ℝ LpOne) :
    vanderwerffTailNorm f ≤ Real.sqrt 2 * ‖f‖ := by
  have hsup : tailSupSq f ≤ ‖f‖ ^ 2 := ciSup_le fun n ↦ sq_apply_basisVec_le f (n + 1)
  have hser : tailSeriesSq f ≤ ‖f‖ ^ 2 :=
    ((summable_tailSeriesSq f).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (sq_apply_basisVec_le f (n + 1)) (by positivity))
      (summable_half_pow_succ.mul_right (‖f‖ ^ 2))).trans_eq
      (by rw [tsum_mul_right, tsum_half_pow_succ, one_mul])
  rw [← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul zero_le_two, vanderwerffTailNorm_eq]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma vanderwerffTailNorm_eq_of_eq_on_succ {f g : StrongDual ℝ LpOne}
    (h : ∀ n : ℕ, f (basisVec (n + 1)) = g (basisVec (n + 1))) :
    vanderwerffTailNorm f = vanderwerffTailNorm g := by
  simp only [vanderwerffTailNorm_eq, tailSupSq, tailSeriesSq, h]

private lemma continuous_vanderwerffTailNorm : Continuous vanderwerffTailNorm := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun {g} hgf ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := add_sub_cancel g f ▸ vanderwerffTailNorm_add_le g (f - g)
  have h2 := add_sub_cancel f g ▸ vanderwerffTailNorm_add_le f (g - f)
  have hsub1 := vanderwerffTailNorm_le_sqrt_two_mul_norm (f - g)
  have hsub2 : vanderwerffTailNorm (g - f) = vanderwerffTailNorm (f - g) := by
    simpa using vanderwerffTailNorm_smul (-1 : ℝ) (f - g)
  have hsqrt2 : Real.sqrt 2 * ‖f - g‖ ≤ 2 * ‖f - g‖ :=
    mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg (f - g))
  have hnorm : ‖f - g‖ < ε / 2 := by rwa [dist_comm, dist_eq_norm] at hgf
  exact ⟨by linarith, by linarith⟩

private lemma convex_sq_sub {a b : ℝ} (hab : a + b = 1) (x y : ℝ) :
    a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
  have hb : b = 1 - a := by linarith
  subst hb; ring

private lemma eq_on_succ_of_vanderwerffTailNorm_sq_combo {f g : StrongDual ℝ LpOne} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (heq : vanderwerffTailNorm (a • f + b • g) ^ 2 =
      a * vanderwerffTailNorm f ^ 2 + b * vanderwerffTailNorm g ^ 2) (n : ℕ) :
    f (basisVec (n + 1)) = g (basisVec (n + 1)) := by
  have hsup_le : tailSupSq (a • f + b • g) ≤ a * tailSupSq f + b * tailSupSq g :=
    ciSup_le fun k ↦ by
      have hid := convex_sq_sub hab (f (basisVec (k + 1))) (g (basisVec (k + 1)))
      have hnn : 0 ≤ a * b * (f (basisVec (k + 1)) - g (basisVec (k + 1))) ^ 2 := by positivity
      have hk : ((a • f + b • g) (basisVec (k + 1))) ^ 2 ≤
          a * (f (basisVec (k + 1))) ^ 2 + b * (g (basisVec (k + 1))) ^ 2 := by
        simp only [add_apply, smul_apply, smul_eq_mul]; linarith
      exact hk.trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_tailSupSq f) k)
        ha.le) (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_tailSupSq g) k) hb.le))
  let q : ℕ → ℝ := fun k ↦ a * ((1 / 2 : ℝ) ^ (k + 1) * (f (basisVec (k + 1))) ^ 2) +
    b * ((1 / 2 : ℝ) ^ (k + 1) * (g (basisVec (k + 1))) ^ 2)
  let p : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) * ((a • f + b • g) (basisVec (k + 1))) ^ 2
  have hq_sum : Summable q :=
    ((summable_tailSeriesSq f).mul_left a).add ((summable_tailSeriesSq g).mul_left b)
  have hp_sum : Summable p := summable_tailSeriesSq (a • f + b • g)
  have hqp_eq : ∀ k : ℕ, q k - p k =
      (1 / 2 : ℝ) ^ (k + 1) * (a * b * (f (basisVec (k + 1)) - g (basisVec (k + 1))) ^ 2) := by
    intro k; dsimp [q, p]; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← convex_sq_sub hab]; ring
  have hqp_nn : ∀ k : ℕ, 0 ≤ q k - p k := fun k ↦ by rw [hqp_eq]; positivity
  have hle_tsum := (hq_sum.sub hp_sum).le_tsum n fun k _ ↦ hqp_nn k
  rw [hq_sum.tsum_sub hp_sum, ((summable_tailSeriesSq f).mul_left a).tsum_add
    ((summable_tailSeriesSq g).mul_left b), tsum_mul_left, tsum_mul_left] at hle_tsum
  change q n - p n ≤ (a * tailSeriesSq f + b * tailSeriesSq g) - tailSeriesSq (a • f + b • g)
    at hle_tsum
  simp only [sq_vanderwerffTailNorm] at heq
  have hzero : q n - p n ≤ 0 := by linarith
  have hterm := le_antisymm (hqp_eq n ▸ hzero) (hqp_eq n ▸ hqp_nn n)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left
    (by positivity))).resolve_left (mul_pos ha hb).ne'))

/-- The equivalent dual norm on $(\ell^1(\mathbb{N}))^*$ used to construct `VanderwerffSpace`. -/
noncomputable def vanderwerffDualNorm (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) : ℝ :=
  if |f (lp.single 1 0 (1 : ℝ))| ≤ vanderwerffTailNorm f then
    Real.sqrt (2 * ((f (lp.single 1 0 (1 : ℝ))) ^ 2 + vanderwerffTailNorm f ^ 2))
  else
    |f (lp.single 1 0 (1 : ℝ))| + vanderwerffTailNorm f

theorem vanderwerffDualNorm_def (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffDualNorm f =
      if |f (lp.single 1 0 (1 : ℝ))| ≤ vanderwerffTailNorm f then
        Real.sqrt (2 * ((f (lp.single 1 0 (1 : ℝ))) ^ 2 + vanderwerffTailNorm f ^ 2))
      else
        |f (lp.single 1 0 (1 : ℝ))| + vanderwerffTailNorm f := by rfl

/-- The weak$^*$-closed dual unit ball $\{f : \mathrm{vanderwerffDualNorm}(f) \le 1\}$ in
$(\ell^1(\mathbb{N}))^*$. -/
def vanderwerffDualBall : Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  {f | vanderwerffDualNorm f ≤ 1}

theorem vanderwerffDualBall_def :
    vanderwerffDualBall = {f | vanderwerffDualNorm f ≤ 1} := by rfl

@[simp, grind =]
theorem mem_vanderwerffDualBall_iff {f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)} :
    f ∈ vanderwerffDualBall ↔ vanderwerffDualNorm f ≤ 1 := by rfl

private noncomputable def varPsi (u v t : ℝ) : ℝ := (u * t + v) / Real.sqrt ((1 + t ^ 2) / 2)
private lemma sqrt_one_add_sq_div_two_pos (t : ℝ) : 0 < Real.sqrt ((1 + t ^ 2) / 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma varPsi_lt_add_of_lt {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v < u)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : varPsi u v t < u + v := by
  rw [varPsi, div_lt_iff₀ (sqrt_one_add_sq_div_two_pos t)]
  have hid : (u + v) ^ 2 * (1 + t ^ 2) - 2 * (u * t + v) ^ 2 =
      (u - v) * (u + v) * (1 - t) * (1 + t) + 2 * u * v * (1 - t) ^ 2 := by ring
  have hpos : 0 < (u - v) * (u + v) * (1 - t) * (1 + t) :=
    mul_pos (mul_pos (mul_pos (sub_pos.mpr hvu) (by linarith)) (sub_pos.mpr ht1)) (by linarith)
  have hnn : 0 ≤ 2 * u * v * (1 - t) ^ 2 := by positivity
  have hrhs_sq : ((u + v) * Real.sqrt ((1 + t ^ 2) / 2)) ^ 2 =
      (u + v) ^ 2 * ((1 + t ^ 2) / 2) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hrhs_nn : 0 ≤ (u + v) * Real.sqrt ((1 + t ^ 2) / 2) := by positivity
  nlinarith only [hid, hpos, hnn, hrhs_sq, hrhs_nn]

private lemma varPsi_le_phi2d {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    varPsi u v t ≤ if u ≤ v then Real.sqrt (2 * (u ^ 2 + v ^ 2)) else u + v := by
  split_ifs with huv
  · rw [varPsi, div_le_iff₀ (sqrt_one_add_sq_div_two_pos t)]
    have hid : (u ^ 2 + v ^ 2) * (1 + t ^ 2) - (u * t + v) ^ 2 = (u - v * t) ^ 2 := by ring
    have hrhs_sq : (Real.sqrt (2 * (u ^ 2 + v ^ 2)) * Real.sqrt ((1 + t ^ 2) / 2)) ^ 2 =
        (u ^ 2 + v ^ 2) * (1 + t ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hrhs_nn : 0 ≤ Real.sqrt (2 * (u ^ 2 + v ^ 2)) * Real.sqrt ((1 + t ^ 2) / 2) := by
      positivity
    nlinarith only [hid, sq_nonneg (u - v * t), hrhs_sq, hrhs_nn]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [varPsi]
    · exact (varPsi_lt_add_of_lt hu hv (lt_of_not_ge huv) ht.1 ht1).le

private lemma exists_mem_Icc_varPsi_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      varPsi u v t = if u ≤ v then Real.sqrt (2 * (u ^ 2 + v ^ 2)) else u + v := by
  split_ifs with huv
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu0 : u = 0 := le_antisymm huv hu
      subst hu0; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [varPsi]⟩
    · refine ⟨u / v, ⟨div_nonneg hu hv_pos.le, div_le_one_of_le₀ huv hv_pos.le⟩, ?_⟩
      rw [varPsi, div_eq_iff (sqrt_one_add_sq_div_two_pos (u / v)).ne']
      have hn1 : 0 ≤ u * (u / v) + v := by positivity
      have hn2 : 0 ≤ Real.sqrt (2 * (u ^ 2 + v ^ 2)) * Real.sqrt ((1 + (u / v) ^ 2) / 2) := by
        positivity
      have hsq : (u * (u / v) + v) ^ 2 =
          (Real.sqrt (2 * (u ^ 2 + v ^ 2)) * Real.sqrt ((1 + (u / v) ^ 2) / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hv_pos.ne']; ring
      nlinarith only [hn1, hn2, hsq]
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [varPsi]⟩

private lemma vanderwerffDualNorm_eq (f : StrongDual ℝ LpOne) :
    vanderwerffDualNorm f =
      if |f (basisVec 0)| ≤ vanderwerffTailNorm f then
        Real.sqrt (2 * ((f (basisVec 0)) ^ 2 + vanderwerffTailNorm f ^ 2))
      else |f (basisVec 0)| + vanderwerffTailNorm f := rfl

private lemma vanderwerffDualNorm_le_iff_forall_Icc {f : StrongDual ℝ LpOne} {C : ℝ} :
    vanderwerffDualNorm f ≤ C ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, varPsi |f (basisVec 0)| (vanderwerffTailNorm f) t ≤ C := by
  have hphi : vanderwerffDualNorm f = if |f (basisVec 0)| ≤ vanderwerffTailNorm f then
      Real.sqrt (2 * (|f (basisVec 0)| ^ 2 + vanderwerffTailNorm f ^ 2))
    else |f (basisVec 0)| + vanderwerffTailNorm f := by simp only [vanderwerffDualNorm_eq, sq_abs]
  rw [hphi]
  obtain ⟨t₀, ht₀, heq⟩ := exists_mem_Icc_varPsi_eq (abs_nonneg _) (vanderwerffTailNorm_nonneg f)
  exact ⟨fun h t ht ↦ (varPsi_le_phi2d (abs_nonneg _) (vanderwerffTailNorm_nonneg f) ht).trans h,
    fun h ↦ heq ▸ h t₀ ht₀⟩

/-- Variational supremum representation of `vanderwerffDualNorm` over $t \in [0, 1]$. -/
theorem vanderwerffDualNorm_eq_sSup_Icc (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffDualNorm f =
      sSup ((fun t : ℝ ↦ (|f (lp.single 1 0 (1 : ℝ))| * t + vanderwerffTailNorm f) /
        Real.sqrt ((1 + t ^ 2) / 2)) '' Set.Icc 0 1) := by
  have hphi : vanderwerffDualNorm f = if |f (basisVec 0)| ≤ vanderwerffTailNorm f then
      Real.sqrt (2 * (|f (basisVec 0)| ^ 2 + vanderwerffTailNorm f ^ 2))
    else |f (basisVec 0)| + vanderwerffTailNorm f := by simp only [vanderwerffDualNorm_eq, sq_abs]
  obtain ⟨t₀, ht₀, heq⟩ := exists_mem_Icc_varPsi_eq (abs_nonneg _) (vanderwerffTailNorm_nonneg f)
  have hub : ∀ x ∈ (fun t : ℝ ↦ varPsi |f (basisVec 0)| (vanderwerffTailNorm f) t) ''
      Set.Icc 0 1, x ≤ vanderwerffDualNorm f := by
    rintro _ ⟨t, ht, rfl⟩; exact vanderwerffDualNorm_le_iff_forall_Icc.mp le_rfl t ht
  exact le_antisymm ((hphi.trans heq.symm).trans_le
    (le_csSup ⟨vanderwerffDualNorm f, hub⟩ ⟨t₀, ht₀, rfl⟩))
    (csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) hub)

private lemma add_le_vanderwerffDualNorm (f : StrongDual ℝ LpOne) :
    |f (basisVec 0)| + vanderwerffTailNorm f ≤ vanderwerffDualNorm f := by
  simpa [varPsi] using vanderwerffDualNorm_le_iff_forall_Icc.mp le_rfl 1 ⟨zero_le_one, le_rfl⟩

/-- The dual norm `vanderwerffDualNorm` is nonnegative. -/
theorem vanderwerffDualNorm_nonneg (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    0 ≤ vanderwerffDualNorm f :=
  (add_nonneg (abs_nonneg _) (vanderwerffTailNorm_nonneg f)).trans (add_le_vanderwerffDualNorm f)

@[simp]
theorem vanderwerffDualNorm_zero :
    vanderwerffDualNorm (0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) = 0 := by
  simp [vanderwerffDualNorm,
    show vanderwerffTailNorm 0 = 0 by simpa using vanderwerffTailNorm_smul 0 0]

/-- Absolute homogeneity of `vanderwerffDualNorm`. -/
theorem vanderwerffDualNorm_smul (c : ℝ) (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffDualNorm (c • f) = |c| * vanderwerffDualNorm f := by
  have hle : ∀ (d : ℝ) (g : StrongDual ℝ LpOne),
      vanderwerffDualNorm (d • g) ≤ |d| * vanderwerffDualNorm g := fun d g ↦
    vanderwerffDualNorm_le_iff_forall_Icc.mpr fun t ht ↦ by
      have hpsi : varPsi |(d • g) (basisVec 0)| (vanderwerffTailNorm (d • g)) t =
          |d| * varPsi |g (basisVec 0)| (vanderwerffTailNorm g) t := by
        simp only [varPsi, smul_apply, smul_eq_mul, abs_mul, vanderwerffTailNorm_smul]; ring
      exact hpsi ▸ mul_le_mul_of_nonneg_left
        (vanderwerffDualNorm_le_iff_forall_Icc.mp le_rfl t ht) (abs_nonneg d)
  refine le_antisymm (hle c f) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hinv := hle c⁻¹ (c • f)
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv

/-- Subadditivity of `vanderwerffDualNorm`. -/
theorem vanderwerffDualNorm_add_le (f g : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    vanderwerffDualNorm (f + g) ≤ vanderwerffDualNorm f + vanderwerffDualNorm g :=
  vanderwerffDualNorm_le_iff_forall_Icc.mpr fun t ht ↦ by
    have hnum : |(f + g) (basisVec 0)| * t + vanderwerffTailNorm (f + g) ≤
        (|f (basisVec 0)| * t + vanderwerffTailNorm f) +
          (|g (basisVec 0)| * t + vanderwerffTailNorm g) := by
      rw [add_apply]
      linarith [mul_le_mul_of_nonneg_right (abs_add_le (f (basisVec 0)) (g (basisVec 0))) ht.1,
        vanderwerffTailNorm_add_le f g]
    exact (div_le_div_of_nonneg_right hnum (sqrt_one_add_sq_div_two_pos t).le).trans
      ((add_div _ _ _).trans_le (add_le_add
        (vanderwerffDualNorm_le_iff_forall_Icc.mp le_rfl t ht)
        (vanderwerffDualNorm_le_iff_forall_Icc.mp le_rfl t ht)))

private lemma abs_apply_basisVec_le_vanderwerffDualNorm (f : StrongDual ℝ LpOne) (k : ℕ) :
    |f (basisVec k)| ≤ vanderwerffDualNorm f := by
  cases k with
  | zero => linarith [add_le_vanderwerffDualNorm f, vanderwerffTailNorm_nonneg f]
  | succ n =>
    linarith [abs_apply_succ_le_vanderwerffTailNorm f n, add_le_vanderwerffDualNorm f,
      abs_nonneg (f (basisVec 0))]

/-- Equivalence bounds $\|f\| \le \mathrm{vanderwerffDualNorm}(f) \le 3 \|f\|$ on
$(\ell^1(\mathbb{N}))^*$. -/
theorem norm_le_vanderwerffDualNorm_and_le_three_mul_norm
    (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :
    ‖f‖ ≤ vanderwerffDualNorm f ∧ vanderwerffDualNorm f ≤ 3 * ‖f‖ := by
  refine ⟨f.opNorm_le_bound (vanderwerffDualNorm_nonneg f) fun x ↦ ?_, ?_⟩
  · have hsingle : ∀ k : ℕ, lp.single 1 k (x k) = x k • basisVec k := fun k ↦ by
      ext j; simp [basisVec, lp.single_apply, Pi.single_apply]
    have hfx : HasSum (fun k : ℕ ↦ x k * f (basisVec k)) (f x) := by
      simpa only [Function.comp_def, hsingle, map_smul, smul_eq_mul] using
        (lp.hasSum_single (p := 1) ENNReal.one_ne_top x).map f f.continuous
    refine hfx.norm_le_of_bounded ((lp.hasSum_norm_one x).mul_left (vanderwerffDualNorm f))
      fun k ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (f (basisVec k)), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_apply_basisVec_le_vanderwerffDualNorm f k)
      (norm_nonneg (x k))
  · have htail := vanderwerffTailNorm_le_sqrt_two_mul_norm f
    rw [vanderwerffDualNorm_eq]; split_ifs with hle
    · rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      have htsq : vanderwerffTailNorm f ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
        have h := (sq_le_sq₀ (vanderwerffTailNorm_nonneg f) (by positivity)).mpr htail
        rwa [mul_pow, Real.sq_sqrt zero_le_two] at h
      linarith [sq_apply_basisVec_le f 0, sq_nonneg ‖f‖, show (3 * ‖f‖) ^ 2 = 9 * ‖f‖ ^ 2 by ring]
    · have hprod : Real.sqrt 2 * ‖f‖ ≤ 2 * ‖f‖ :=
        mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg f)
      linarith [abs_apply_basisVec_le f 0]

private lemma ext_of_forall_basisVec {f g : StrongDual ℝ LpOne}
    (h : ∀ k : ℕ, f (basisVec k) = g (basisVec k)) : f = g := by
  have hsub : ∀ k : ℕ, (f - g) (basisVec k) = 0 := fun k ↦ by simp [h k]
  have htail : vanderwerffTailNorm (f - g) = 0 := by
    simp [vanderwerffTailNorm_eq, tailSupSq, tailSeriesSq, hsub]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((norm_le_vanderwerffDualNorm_and_le_three_mul_norm (f - g)).1.trans_eq
      (by simp [vanderwerffDualNorm_eq, hsub 0, htail])))

private lemma zero_mem_vanderwerffDualBall : (0 : StrongDual ℝ LpOne) ∈ vanderwerffDualBall := by
  simp [vanderwerffDualBall]

private lemma neg_mem_vanderwerffDualBall {f : StrongDual ℝ LpOne} (hf : f ∈ vanderwerffDualBall) :
    -f ∈ vanderwerffDualBall := by
  rw [mem_vanderwerffDualBall_iff, show -f = (-1 : ℝ) • f by simp, vanderwerffDualNorm_smul]
  simpa using hf

private lemma convex_vanderwerffDualBall : Convex ℝ vanderwerffDualBall := by
  intro f hf g hg a b ha hb hab
  rw [mem_vanderwerffDualBall_iff] at hf hg ⊢
  refine (vanderwerffDualNorm_add_le _ _).trans ?_
  rw [vanderwerffDualNorm_smul, vanderwerffDualNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith only [ha, hb, hab, hf, hg]

private lemma isClosed_toWeakDual_image_vanderwerffDualBall :
    IsClosed (StrongDual.toWeakDual '' vanderwerffDualBall) := by
  have himg : StrongDual.toWeakDual '' vanderwerffDualBall =
      WeakDual.toStrongDual ⁻¹' vanderwerffDualBall := by
    ext φ; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf, fun h ↦ ⟨WeakDual.toStrongDual φ, h, rfl⟩⟩
  have hpre : WeakDual.toStrongDual ⁻¹' vanderwerffDualBall =
      ⋂ t ∈ Set.Icc (0 : ℝ) 1, ⋂ m : ℕ, ⋂ N : ℕ,
        {φ : WeakDual ℝ LpOne | |φ (basisVec 0)| * t +
          Real.sqrt ((φ (basisVec (m + 1))) ^ 2 +
            ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * (φ (basisVec (k + 1))) ^ 2) ≤
          Real.sqrt ((1 + t ^ 2) / 2)} := by
    ext φ
    simp only [mem_preimage, mem_vanderwerffDualBall_iff, vanderwerffDualNorm_le_iff_forall_Icc,
      mem_iInter, mem_ofPred_eq]
    refine ⟨fun h t ht m N ↦ ?_, fun h t ht ↦ ?_⟩
    · have ht_le := (div_le_one (sqrt_one_add_sq_div_two_pos t)).mp (h t ht)
      rw [WeakDual.toStrongDual_apply] at ht_le
      have hmN := (vanderwerffTailNorm_le_iff_forall_tailApprox
        (vanderwerffTailNorm_nonneg (WeakDual.toStrongDual φ))).mp le_rfl m N
      exact (add_le_add le_rfl hmN).trans ht_le
    · rw [varPsi, div_le_one (sqrt_one_add_sq_div_two_pos t), WeakDual.toStrongDual_apply]
      have h00 : 0 ≤ Real.sqrt ((1 + t ^ 2) / 2) - |φ (basisVec 0)| * t :=
        sub_nonneg.mpr ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (h t ht 0 0))
      have htail : vanderwerffTailNorm (WeakDual.toStrongDual φ) ≤
          Real.sqrt ((1 + t ^ 2) / 2) - |φ (basisVec 0)| * t :=
        (vanderwerffTailNorm_le_iff_forall_tailApprox h00).mpr fun m N ↦
          le_sub_iff_add_le'.mpr (h t ht m N)
      exact le_sub_iff_add_le'.mp htail
  rw [himg, hpre]
  refine isClosed_biInter fun t _ ↦ isClosed_iInter fun m ↦ isClosed_iInter fun N ↦ ?_
  have heval : ∀ x : LpOne, Continuous (fun φ : WeakDual ℝ LpOne ↦ φ x) :=
    fun x ↦ WeakBilin.eval_continuous (topDualPairing ℝ LpOne) x
  have hsum : ∀ M : ℕ, Continuous (fun φ : WeakDual ℝ LpOne ↦
      ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * (φ (basisVec (k + 1))) ^ 2) := fun M ↦ by
    induction M with
    | zero => simpa using continuous_const
    | succ M ih =>
      have hfn : (fun φ : WeakDual ℝ LpOne ↦
          ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ (k + 1) * (φ (basisVec (k + 1))) ^ 2) =
          fun φ ↦ (∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) * (φ (basisVec (k + 1))) ^ 2) +
            (1 / 2 : ℝ) ^ (M + 1) * (φ (basisVec (M + 1))) ^ 2 := by
        ext φ; exact Finset.sum_range_succ _ M
      rw [hfn]
      exact ih.add (continuous_const.mul ((heval (basisVec (M + 1))).pow 2))
  exact isClosed_le (((continuous_abs.comp (heval (basisVec 0))).mul continuous_const).add
    (Real.continuous_sqrt.comp (((heval (basisVec (m + 1))).pow 2).add (hsum N)))) continuous_const

end DualBall

/-! ### Step 2: Primal Space `VanderwerffSpace` and Bipolar Dual Identification -/

section PrimalAndBipolar

/-- Vanderwerff's renorming of $\ell^1(\mathbb{N})$, constructed as the polar primal space of
`vanderwerffDualBall`. -/
@[ext]
structure VanderwerffSpace where
  /-- Construct a vector in `VanderwerffSpace` from its underlying $\ell^1(\mathbb{N})$ vector. -/
  ofLp ::
  /-- The underlying $\ell^1(\mathbb{N})$ vector. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 1

/-- Additive commutative group structure on `VanderwerffSpace`. -/
noncomputable instance : AddCommGroup VanderwerffSpace where
  zero := ⟨0⟩
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul z x := ⟨z • x.toLp⟩
  add_assoc x y z := VanderwerffSpace.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := VanderwerffSpace.ext (zero_add x.toLp)
  add_zero x := VanderwerffSpace.ext (add_zero x.toLp)
  nsmul_zero x := VanderwerffSpace.ext (zero_smul ℕ x.toLp)
  nsmul_succ n x := VanderwerffSpace.ext (AddMonoid.nsmul_succ n x.toLp)
  zsmul_zero' x := VanderwerffSpace.ext (SubNegMonoid.zsmul_zero' x.toLp)
  zsmul_succ' n x := VanderwerffSpace.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := VanderwerffSpace.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  sub_eq_add_neg x y := VanderwerffSpace.ext (sub_eq_add_neg x.toLp y.toLp)
  neg_add_cancel x := VanderwerffSpace.ext (neg_add_cancel x.toLp)
  add_comm x y := VanderwerffSpace.ext (add_comm x.toLp y.toLp)

/-- Real vector space structure on `VanderwerffSpace`. -/
noncomputable instance : Module ℝ VanderwerffSpace where
  smul c x := ⟨c • x.toLp⟩
  one_smul x := VanderwerffSpace.ext (one_smul ℝ x.toLp)
  mul_smul a b x := VanderwerffSpace.ext (mul_smul a b x.toLp)
  smul_zero a := VanderwerffSpace.ext (smul_zero a)
  smul_add a x y := VanderwerffSpace.ext (smul_add a x.toLp y.toLp)
  add_smul a b x := VanderwerffSpace.ext (add_smul a b x.toLp)
  zero_smul x := VanderwerffSpace.ext (zero_smul ℝ x.toLp)

@[simp] theorem VanderwerffSpace.toLp_zero : (0 : VanderwerffSpace).toLp = 0 := by rfl
@[simp] theorem VanderwerffSpace.toLp_add (x y : VanderwerffSpace) :
    (x + y).toLp = x.toLp + y.toLp := by rfl
@[simp] theorem VanderwerffSpace.toLp_neg (x : VanderwerffSpace) : (-x).toLp = -x.toLp := by rfl
@[simp] theorem VanderwerffSpace.toLp_sub (x y : VanderwerffSpace) :
    (x - y).toLp = x.toLp - y.toLp := by rfl
@[simp] theorem VanderwerffSpace.toLp_smul (c : ℝ) (x : VanderwerffSpace) :
    (c • x).toLp = c • x.toLp := by rfl

/-- Primal norm on `VanderwerffSpace` defined as the supremum over `vanderwerffDualBall`. -/
noncomputable instance : Norm VanderwerffSpace where
  norm x := sSup ((fun f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ |f x.toLp|) ''
    vanderwerffDualBall)

theorem VanderwerffSpace.norm_def (x : VanderwerffSpace) :
    ‖x‖ = sSup ((fun f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ↦ |f x.toLp|) ''
      vanderwerffDualBall) := by rfl

private lemma bddAbove_image_vanderwerffDualBall (z : LpOne) :
    BddAbove ((fun f : StrongDual ℝ LpOne ↦ |f z|) '' vanderwerffDualBall) := by
  refine ⟨‖z‖, ?_⟩; rintro _ ⟨f, hf, rfl⟩
  have hfn : ‖f‖ ≤ 1 := (norm_le_vanderwerffDualNorm_and_le_three_mul_norm f).1.trans hf
  exact (Real.norm_eq_abs (f z)).symm.trans_le
    ((f.le_opNorm z).trans ((mul_le_mul_of_nonneg_right hfn (norm_nonneg z)).trans_eq (one_mul _)))

/-- Norm equivalence $(1 / 3) \|x.\mathrm{toLp}\| \le \|x\| \le \|x.\mathrm{toLp}\|$ on
`VanderwerffSpace`. -/
theorem VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp (x : VanderwerffSpace) :
    (1 / 3 : ℝ) * ‖x.toLp‖ ≤ ‖x‖ ∧ ‖x‖ ≤ ‖x.toLp‖ := by
  rw [VanderwerffSpace.norm_def]
  refine ⟨?_, csSup_le ⟨0, 0, zero_mem_vanderwerffDualBall, by simp⟩ ?_⟩
  · rcases eq_or_ne x.toLp 0 with hx0 | hx
    · rw [hx0, norm_zero, mul_zero]
      exact le_csSup_of_le (bddAbove_image_vanderwerffDualBall 0)
        ⟨0, zero_mem_vanderwerffDualBall, rfl⟩ (by simp)
    · obtain ⟨f₀, hf₀_norm, hf₀_eval⟩ := exists_dual_vector ℝ x.toLp (norm_ne_zero_iff.mpr hx)
      have hf_mem : (1 / 3 : ℝ) • f₀ ∈ vanderwerffDualBall := by
        rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_smul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
        have hbd := (norm_le_vanderwerffDualNorm_and_le_three_mul_norm f₀).2
        rw [hf₀_norm, mul_one] at hbd; linarith
      refine le_csSup_of_le (bddAbove_image_vanderwerffDualBall x.toLp) ⟨_, hf_mem, rfl⟩ ?_
      simp [hf₀_eval, abs_mul, abs_of_nonneg (norm_nonneg x.toLp)]
  · rintro _ ⟨f, hf, rfl⟩; dsimp only
    have hfn : ‖f‖ ≤ 1 := (norm_le_vanderwerffDualNorm_and_le_three_mul_norm f).1.trans hf
    exact (Real.norm_eq_abs (f x.toLp)).symm.trans_le ((f.le_opNorm x.toLp).trans
      ((mul_le_mul_of_nonneg_right hfn (norm_nonneg x.toLp)).trans_eq (one_mul _)))

private lemma vanderwerff_norm_smul_le (c : ℝ) (x : VanderwerffSpace) : ‖c • x‖ ≤ |c| * ‖x‖ := by
  rw [VanderwerffSpace.norm_def]
  refine csSup_le ⟨0, 0, zero_mem_vanderwerffDualBall, by simp⟩ ?_
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  rw [VanderwerffSpace.toLp_smul, map_smul, smul_eq_mul, abs_mul, VanderwerffSpace.norm_def]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_image_vanderwerffDualBall x.toLp) ⟨f, hf, rfl⟩) (abs_nonneg c)

/-- Normed additive commutative group structure on `VanderwerffSpace`. -/
noncomputable instance : NormedAddCommGroup VanderwerffSpace :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ le_trans (by positivity)
        (VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp x).1
      norm_smul := fun c x ↦ by
        rw [Real.norm_eq_abs]; refine le_antisymm (vanderwerff_norm_smul_le c x) ?_
        rcases eq_or_ne c 0 with rfl | hc
        · rw [zero_smul, abs_zero, zero_mul]
          exact le_trans (by positivity) (VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp 0).1
        · have hinv := vanderwerff_norm_smul_le c⁻¹ (c • x)
          rw [inv_smul_smul₀ hc, abs_inv] at hinv
          exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hinv
      norm_triangle := fun x y ↦ by
        rw [VanderwerffSpace.norm_def]
        refine csSup_le ⟨0, 0, zero_mem_vanderwerffDualBall, by simp⟩ ?_
        rintro _ ⟨f, hf, rfl⟩; dsimp only
        rw [VanderwerffSpace.toLp_add, map_add, VanderwerffSpace.norm_def,
          VanderwerffSpace.norm_def]
        exact (abs_add_le _ _).trans (add_le_add
          (le_csSup (bddAbove_image_vanderwerffDualBall x.toLp) ⟨f, hf, rfl⟩)
          (le_csSup (bddAbove_image_vanderwerffDualBall y.toLp) ⟨f, hf, rfl⟩))
      norm_eq_zero_iff := fun x ↦ ⟨fun h ↦ VanderwerffSpace.ext (norm_le_zero_iff.mp (by
          linarith [(VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp x).1,
            norm_nonneg x.toLp])),
        fun h ↦ h ▸ le_antisymm
          ((VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp 0).2.trans_eq (by simp))
          (le_trans (by positivity) (VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp 0).1)⟩ }

/-- Real normed space structure on `VanderwerffSpace`. -/
noncomputable instance : NormedSpace ℝ VanderwerffSpace where
  norm_smul_le c x := by rw [Real.norm_eq_abs]; exact vanderwerff_norm_smul_le c x

/-- Continuous linear equivalence between `VanderwerffSpace` and $\ell^1(\mathbb{N})$. -/
noncomputable def vanderwerffSpaceEquiv : VanderwerffSpace ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := VanderwerffSpace.toLp, invFun := VanderwerffSpace.ofLp
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 3 1
    (fun x ↦ by
      have h := (VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp x).1
      change ‖x.toLp‖ ≤ 3 * ‖x‖; linarith)
    (fun y ↦ by
      have h := (VanderwerffSpace.third_norm_toLp_le_and_norm_le_toLp ⟨y⟩).2
      change ‖(⟨y⟩ : VanderwerffSpace)‖ ≤ 1 * ‖y‖; linarith)

@[simp] theorem vanderwerffSpaceEquiv_apply (x : VanderwerffSpace) :
    vanderwerffSpaceEquiv x = x.toLp := by rfl
@[simp] theorem vanderwerffSpaceEquiv_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) 1) :
    vanderwerffSpaceEquiv.symm y = VanderwerffSpace.ofLp y := by rfl

/-- Completeness of `VanderwerffSpace` inherited via `vanderwerffSpaceEquiv`. -/
instance : CompleteSpace VanderwerffSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (vanderwerffSpaceEquiv.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
  exact ⟨vanderwerffSpaceEquiv.symm y,
    by simpa [Function.comp_def] using (vanderwerffSpaceEquiv.symm.continuous.tendsto y).comp hy⟩

/-- Nontriviality of `VanderwerffSpace`. -/
instance : Nontrivial VanderwerffSpace :=
  ⟨0, VanderwerffSpace.ofLp (basisVec 0), fun h ↦ by
    have h0 : (0 : LpOne) 0 = (basisVec 0) 0 := congrArg (fun x : VanderwerffSpace ↦ x.toLp 0) h
    simp [basisVec] at h0⟩

/-- Separability of `VanderwerffSpace`. -/
instance : TopologicalSpace.SeparableSpace VanderwerffSpace := by
  have : TopologicalSpace.SeparableSpace LpOne := lp.separableSpace ENNReal.one_ne_top
  exact vanderwerffSpaceEquiv.symm.surjective.denseRange.separableSpace
    vanderwerffSpaceEquiv.symm.continuous

/-- Dual continuous linear equivalence identifying `(VanderwerffSpace)*` with
$(\ell^1(\mathbb{N}))^*$. -/
noncomputable def vanderwerffDualEquiv :
    StrongDual ℝ VanderwerffSpace ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  vanderwerffSpaceEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] theorem vanderwerffDualEquiv_apply (g : StrongDual ℝ VanderwerffSpace)
    (y : lp (fun _ : ℕ ↦ ℝ) 1) : vanderwerffDualEquiv g y = g (VanderwerffSpace.ofLp y) := by rfl
@[simp] theorem vanderwerffDualEquiv_symm_apply (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
    (x : VanderwerffSpace) : vanderwerffDualEquiv.symm f x = f x.toLp := by rfl

/-- Bipolar characterization of the dual closed unit ball of `VanderwerffSpace`:
$\|g\| \le 1$ if and only if `vanderwerffDualEquiv g ∈ vanderwerffDualBall`. -/
theorem norm_le_one_iff_mem_vanderwerffDualBall (g : StrongDual ℝ VanderwerffSpace) :
    ‖g‖ ≤ 1 ↔ vanderwerffDualEquiv g ∈ vanderwerffDualBall := by
  refine ⟨fun hg ↦ ?_, fun hf ↦ g.opNorm_le_bound zero_le_one fun x ↦ ?_⟩
  · by_contra hf_not
    have hfw_not : StrongDual.toWeakDual (vanderwerffDualEquiv g) ∉
        StrongDual.toWeakDual '' vanderwerffDualBall := by
      rintro ⟨h, hh, heq⟩; exact hf_not (StrongDual.toWeakDual.injective heq ▸ hh)
    obtain ⟨L, u, hLBw, huL⟩ := geometric_hahn_banach_closed_point
      (convex_vanderwerffDualBall.linear_image StrongDual.toWeakDual.toLinearMap)
      isClosed_toWeakDual_image_vanderwerffDualBall hfw_not
    obtain ⟨z, hz⟩ := WeakDual.exists_forall_apply_eq_apply L
    have hprimal : ‖VanderwerffSpace.ofLp z‖ ≤ u := by
      rw [VanderwerffSpace.norm_def]
      refine csSup_le ⟨0, 0, zero_mem_vanderwerffDualBall, by simp⟩ ?_
      rintro _ ⟨h, hh, rfl⟩; dsimp only
      have h1 := hLBw _ ⟨h, hh, rfl⟩; rw [hz] at h1
      have h2 := hLBw _ ⟨-h, neg_mem_vanderwerffDualBall hh, rfl⟩; rw [hz] at h2
      change h z < u at h1; change (-h) z < u at h2; rw [neg_apply] at h2
      exact abs_le.mpr ⟨by linarith, h1.le⟩
    rw [hz] at huL; change u < g (VanderwerffSpace.ofLp z) at huL
    have hle := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((g.le_opNorm _).trans
      ((mul_le_mul hg hprimal (norm_nonneg _) zero_le_one).trans_eq (one_mul u))))
    linarith
  · rw [one_mul, Real.norm_eq_abs, VanderwerffSpace.norm_def]
    exact (show g x = vanderwerffDualEquiv g x.toLp by simp) ▸
      le_csSup (bddAbove_image_vanderwerffDualBall x.toLp) ⟨vanderwerffDualEquiv g, hf, rfl⟩

/-- Exact dual norm identity
$\|g\| = \mathrm{vanderwerffDualNorm}(\mathrm{vanderwerffDualEquiv}\;g)$ for all
$g \in (\mathrm{VanderwerffSpace})^*$. -/
theorem norm_eq_vanderwerffDualNorm (g : StrongDual ℝ VanderwerffSpace) :
    ‖g‖ = vanderwerffDualNorm (vanderwerffDualEquiv g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hmem : vanderwerffDualEquiv (‖g‖⁻¹ • g) ∈ vanderwerffDualBall := by
      rw [← norm_le_one_iff_mem_vanderwerffDualBall, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
    rw [mem_vanderwerffDualBall_iff, map_smul, vanderwerffDualNorm_smul,
      abs_of_pos (inv_pos.mpr hgn), inv_mul_le_iff₀ hgn, mul_one] at hmem
    have hfn : 0 < vanderwerffDualNorm (vanderwerffDualEquiv g) :=
      (norm_pos_iff.mpr (vanderwerffDualEquiv.injective.ne hg)).trans_le
        (norm_le_vanderwerffDualNorm_and_le_three_mul_norm _).1
    have hle : ‖(vanderwerffDualNorm (vanderwerffDualEquiv g))⁻¹ • g‖ ≤ 1 := by
      rw [norm_le_one_iff_mem_vanderwerffDualBall, mem_vanderwerffDualBall_iff, map_smul,
        vanderwerffDualNorm_smul, abs_of_pos (inv_pos.mpr hfn), inv_mul_cancel₀ hfn.ne']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfn),
      inv_mul_le_iff₀ hfn, mul_one] at hle
    exact le_antisymm hle hmem

private lemma image_vanderwerffDualEquiv_extremePoints :
    vanderwerffDualEquiv ''
        (Metric.closedBall (0 : StrongDual ℝ VanderwerffSpace) 1).extremePoints ℝ =
      vanderwerffDualBall.extremePoints ℝ := by
  have hball : (vanderwerffDualEquiv.toLinearEquiv : StrongDual ℝ VanderwerffSpace → _) ''
      Metric.closedBall (0 : StrongDual ℝ VanderwerffSpace) 1 = vanderwerffDualBall := by
    ext f; refine ⟨fun ⟨g, hg, hfg⟩ ↦ hfg ▸ (norm_le_one_iff_mem_vanderwerffDualBall g).mp
      (mem_closedBall_zero_iff.mp hg), fun hf ↦ ⟨vanderwerffDualEquiv.symm f, ?_,
      vanderwerffDualEquiv.apply_symm_apply f⟩⟩
    rwa [mem_closedBall_zero_iff, norm_le_one_iff_mem_vanderwerffDualBall,
      vanderwerffDualEquiv.apply_symm_apply]
  change (vanderwerffDualEquiv.toLinearEquiv : StrongDual ℝ VanderwerffSpace → _) ''
      (Metric.closedBall (0 : StrongDual ℝ VanderwerffSpace) 1).extremePoints ℝ =
    vanderwerffDualBall.extremePoints ℝ
  rw [← hball]; exact image_extremePoints vanderwerffDualEquiv.toLinearEquiv _

private noncomputable def vanderwerffWeakDualHomeomorph :
    WeakDual ℝ VanderwerffSpace ≃ₜ WeakDual ℝ LpOne where
  toFun φ := StrongDual.toWeakDual (vanderwerffDualEquiv (WeakDual.toStrongDual φ))
  invFun ψ := StrongDual.toWeakDual (vanderwerffDualEquiv.symm (WeakDual.toStrongDual ψ))
  left_inv φ := by simp
  right_inv ψ := by simp
  continuous_toFun := WeakBilin.continuous_of_continuous_eval _ fun y ↦
    WeakBilin.eval_continuous (topDualPairing ℝ VanderwerffSpace) (VanderwerffSpace.ofLp y)
  continuous_invFun := WeakBilin.continuous_of_continuous_eval _ fun x ↦
    WeakBilin.eval_continuous (topDualPairing ℝ LpOne) x.toLp

private lemma vanderwerffWeakDualHomeomorph_toWeakDual (g : StrongDual ℝ VanderwerffSpace) :
    vanderwerffWeakDualHomeomorph (StrongDual.toWeakDual g) =
      StrongDual.toWeakDual (vanderwerffDualEquiv g) := rfl

end PrimalAndBipolar

/-! ### Step 3: Failure of Strong $\mathcal{K}$-MIP on `VanderwerffSpace` -/

section NotStrongKMIP

private lemma abs_apply_zero_le_half_or_eq_one_of_mem_extremePoints {f : StrongDual ℝ LpOne}
    (hf : f ∈ vanderwerffDualBall.extremePoints ℝ) :
    |f (basisVec 0)| ≤ 1 / 2 ∨ |f (basisVec 0)| = 1 := by
  by_contra hnot; push Not at hnot
  have hf_ball : vanderwerffDualNorm f ≤ 1 := hf.1
  let a : ℝ := f (basisVec 0)
  let r : ℝ := vanderwerffTailNorm f
  have ha_gt : 1 / 2 < |a| := hnot.1
  have ha_lt : |a| < 1 := lt_of_le_of_ne
    ((abs_apply_basisVec_le_vanderwerffDualNorm f 0).trans hf_ball) hnot.2
  have hr_lt_a : r < |a| := by
    by_contra! haler
    have hsq : 2 * (a ^ 2 + r ^ 2) ≤ 1 := by
      have h := hf_ball
      rw [vanderwerffDualNorm_eq, ite_eq_left haler, Real.sqrt_le_one] at h
      exact h
    have ha_sq : 1 / 4 < a ^ 2 := by rw [← sq_abs]; nlinarith only [ha_gt]
    nlinarith only [hsq, ha_sq, ha_gt, haler]
  have har_le : |a| + r ≤ 1 := by
    simpa [vanderwerffDualNorm_eq, a, r, not_le.mpr hr_lt_a] using hf_ball
  let f_tail : StrongDual ℝ LpOne := f - a • coordCLM 0
  have hft_0 : f_tail (basisVec 0) = 0 := by simp [f_tail, a, coordCLM_basisVec_self]
  have hft_tail : vanderwerffTailNorm f_tail = r :=
    vanderwerffTailNorm_eq_of_eq_on_succ fun n ↦ by
      simp [f_tail, coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm]
  rcases eq_or_lt_of_le (vanderwerffTailNorm_nonneg f) with hr0 | hr_pos
  · have hf_eq : f = a • coordCLM 0 := ext_of_forall_basisVec fun k ↦ by
      cases k with
      | zero => simp [a, coordCLM_basisVec_self]
      | succ n =>
        have hb := (abs_apply_succ_le_vanderwerffTailNorm f_tail n).trans_eq
          (hft_tail.trans hr0.symm)
        have h0 : f_tail (basisVec (n + 1)) = 0 := abs_nonpos_iff.mp hb
        simpa [f_tail, coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm, sub_eq_zero] using h0
    have hc_mem : coordCLM 0 ∈ vanderwerffDualBall := by
      have ht0 : vanderwerffTailNorm (coordCLM 0) = 0 := by
        rw [vanderwerffTailNorm_eq_of_eq_on_succ (g := 0) fun n ↦ by
          simp [coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm]]
        simpa using vanderwerffTailNorm_smul 0 0
      rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq, coordCLM_basisVec_self, ht0]
      norm_num
    have ha_bounds := abs_lt.mp ha_lt
    have hseg : f ∈ openSegment ℝ (coordCLM 0) (-coordCLM 0) :=
      ⟨(1 + a) / 2, (1 - a) / 2, by linarith, by linarith, by ring,
        by rw [hf_eq]; module⟩
    have heval := congrArg (fun g : StrongDual ℝ LpOne ↦ g (basisVec 0))
      (hf.2 hc_mem (neg_mem_vanderwerffDualBall hc_mem) hseg)
    rw [coordCLM_basisVec_self] at heval
    linarith [ha_bounds.2]
  · change 0 < r at hr_pos
    let η : ℝ := min (r / 2) ((|a| - r) / 3)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hη_r : η ≤ r / 2 := min_le_left _ _
    have hη_ar : η ≤ (|a| - r) / 3 := min_le_right _ _
    let σ : ℝ := if 0 ≤ a then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have ha_eq : a = σ * |a| := by
      dsimp [σ]; split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (lt_of_not_ge h0)]
    let f₁ : StrongDual ℝ LpOne := (a + σ * η) • coordCLM 0 + ((r - η) / r) • f_tail
    let f₂ : StrongDual ℝ LpOne := (a - σ * η) • coordCLM 0 + ((r + η) / r) • f_tail
    have hf₁_tail : vanderwerffTailNorm f₁ = r - η := by
      rw [vanderwerffTailNorm_eq_of_eq_on_succ (g := ((r - η) / r) • f_tail) fun n ↦ by
        simp [f₁, coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm],
        vanderwerffTailNorm_smul, abs_of_pos (div_pos (by linarith) hr_pos), hft_tail,
        div_mul_cancel₀ _ hr_pos.ne']
    have hf₂_tail : vanderwerffTailNorm f₂ = r + η := by
      rw [vanderwerffTailNorm_eq_of_eq_on_succ (g := ((r + η) / r) • f_tail) fun n ↦ by
        simp [f₂, coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm],
        vanderwerffTailNorm_smul, abs_of_pos (div_pos (by linarith) hr_pos), hft_tail,
        div_mul_cancel₀ _ hr_pos.ne']
    have hf₁_abs : |f₁ (basisVec 0)| = |a| + η := by
      have hf₁_0 : f₁ (basisVec 0) = a + σ * η := by simp [f₁, coordCLM_basisVec_self, hft_0]
      rw [hf₁_0, show a + σ * η = σ * (|a| + η) by rw [mul_add, ← ha_eq], abs_mul, hσ_abs,
        one_mul, abs_of_pos (by linarith)]
    have hf₂_abs : |f₂ (basisVec 0)| = |a| - η := by
      have hf₂_0 : f₂ (basisVec 0) = a - σ * η := by simp [f₂, coordCLM_basisVec_self, hft_0]
      rw [hf₂_0, show a - σ * η = σ * (|a| - η) by rw [mul_sub, ← ha_eq], abs_mul, hσ_abs,
        one_mul, abs_of_pos (by linarith)]
    have hf₁_mem : f₁ ∈ vanderwerffDualBall := by
      rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq, hf₁_abs, hf₁_tail,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith)))]
      linarith
    have hf₂_mem : f₂ ∈ vanderwerffDualBall := by
      rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq, hf₂_abs, hf₂_tail,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (by linarith)))]
      linarith
    have hmid : (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂ = f := by
      have hcr : (1 / 2 : ℝ) * ((r - η) / r) + (1 / 2 : ℝ) * ((r + η) / r) = 1 := by
        field_simp [hr_pos.ne']; ring
      calc
        (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
          = ((1 / 2 : ℝ) * (a + σ * η) + (1 / 2 : ℝ) * (a - σ * η)) • coordCLM 0 +
              ((1 / 2 : ℝ) * ((r - η) / r) + (1 / 2 : ℝ) * ((r + η) / r)) • f_tail := by
              dsimp [f₁, f₂]; module
        _ = a • coordCLM 0 + (1 : ℝ) • f_tail := by
            rw [show (1 / 2 : ℝ) * (a + σ * η) + (1 / 2 : ℝ) * (a - σ * η) = a by ring, hcr]
        _ = f := by dsimp [f_tail]; module
    have heq := hf.2 hf₁_mem hf₂_mem ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
    have heval : |f₁ (basisVec 0)| = |a| := by rw [heq]
    linarith [hf₁_abs]

/-- `VanderwerffSpace` does not have the strong $\mathcal{K}$-Mazur intersection property. -/
theorem not_hasStrongCMIP_compactSubsets_vanderwerffSpace :
    ¬ HasStrongCMIP VanderwerffSpace (compactSubsets VanderwerffSpace) := by
  intro hStrong
  have hdense := hasStrongCMIP_compactSubsets_iff_weakStar_dense_extremePoints.mp hStrong
  have ht_pos : 0 < vanderwerffTailNorm (coordCLM 1) := lt_of_lt_of_le zero_lt_one
    (by simpa [coordCLM_basisVec_self] using abs_apply_succ_le_vanderwerffTailNorm (coordCLM 1) 0)
  let c₁ : ℝ := 1 / (4 * vanderwerffTailNorm (coordCLM 1))
  let f₀ : StrongDual ℝ LpOne := (3 / 4 : ℝ) • coordCLM 0 + c₁ • coordCLM 1
  have hf₀_0 : f₀ (basisVec 0) = 3 / 4 := by
    simp [f₀, coordCLM_basisVec_self, coordCLM_basisVec_ne one_ne_zero]
  have hf₀_tail : vanderwerffTailNorm f₀ = 1 / 4 := by
    rw [vanderwerffTailNorm_eq_of_eq_on_succ (g := c₁ • coordCLM 1) fun n ↦ by
      simp [f₀, coordCLM_basisVec_ne (Nat.succ_ne_zero n).symm],
      vanderwerffTailNorm_smul, abs_of_pos (by positivity : 0 < c₁)]
    dsimp [c₁]; field_simp [ht_pos.ne']
  have hf₀_norm : vanderwerffDualNorm f₀ = 1 := by
    rw [vanderwerffDualNorm_eq, show |f₀ (basisVec 0)| = 3 / 4 by rw [hf₀_0]; norm_num, hf₀_tail,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
    norm_num
  have hg₀_sph : vanderwerffDualEquiv.symm f₀ ∈
      Metric.sphere (0 : StrongDual ℝ VanderwerffSpace) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_eq_vanderwerffDualNorm,
      vanderwerffDualEquiv.apply_symm_apply, hf₀_norm]
  have himg_cl := mem_image_of_mem vanderwerffWeakDualHomeomorph
    (Set.mem_preimage.mp (hdense hg₀_sph))
  rw [vanderwerffWeakDualHomeomorph.image_closure, vanderwerffWeakDualHomeomorph_toWeakDual,
    vanderwerffDualEquiv.apply_symm_apply, ← Set.image_comp,
    show (vanderwerffWeakDualHomeomorph ∘ StrongDual.toWeakDual) =
      (StrongDual.toWeakDual ∘ vanderwerffDualEquiv) from rfl,
    Set.image_comp, image_vanderwerffDualEquiv_extremePoints] at himg_cl
  have hev : Continuous (fun φ : WeakDual ℝ LpOne ↦ |φ (basisVec 0)|) :=
    continuous_abs.comp (WeakBilin.eval_continuous (topDualPairing ℝ LpOne) (basisVec 0))
  have hf₀_in : StrongDual.toWeakDual f₀ ∈
      ({φ | |φ (basisVec 0)| ≤ 1 / 2} ∪ {φ | |φ (basisVec 0)| = 1}) :=
    closure_minimal (by rintro _ ⟨f, hf, rfl⟩; exact
      abs_apply_zero_le_half_or_eq_one_of_mem_extremePoints hf)
      ((isClosed_le hev continuous_const).union (isClosed_eq hev continuous_const)) himg_cl
  rcases hf₀_in with hle | heq
  · change |f₀ (basisVec 0)| ≤ 1 / 2 at hle; rw [hf₀_0] at hle; norm_num at hle
  · change |f₀ (basisVec 0)| = 1 at heq; rw [hf₀_0] at heq; norm_num at heq

/-- `VanderwerffSpace` does not have the strong $\mathcal{F}$-Mazur intersection property. -/
theorem not_hasStrongCMIP_finiteDimSubsets_vanderwerffSpace :
    ¬ HasStrongCMIP VanderwerffSpace (finiteDimSubsets VanderwerffSpace) :=
  fun h ↦ not_hasStrongCMIP_compactSubsets_vanderwerffSpace
    (hasStrongCMIP_compactSubsets_iff_finiteDimSubsets.mpr h)

/-- `VanderwerffSpace` does not have the strong $\mathcal{W}$-Mazur intersection property. -/
theorem not_hasStrongCMIP_weakCompactSubsets_vanderwerffSpace :
    ¬ HasStrongCMIP VanderwerffSpace (weakCompactSubsets VanderwerffSpace) :=
  fun h ↦ not_hasStrongCMIP_compactSubsets_vanderwerffSpace
    (h.mono_anti compactSubsets_subset_weakCompactSubsets)

/-- `VanderwerffSpace` does not have the classical Mazur intersection property
(`boundedSubsets`). -/
theorem not_hasCMIP_boundedSubsets_vanderwerffSpace :
    ¬ HasCMIP VanderwerffSpace (boundedSubsets VanderwerffSpace) :=
  fun h ↦ not_hasStrongCMIP_weakCompactSubsets_vanderwerffSpace
    ((hasStrongCMIP_boundedSubsets_iff_hasCMIP.mpr h).mono_anti
      weakCompactSubsets_subset_boundedSubsets)

end NotStrongKMIP

/-! ### Step 4: Ellipsoid Cap Extreme Points, $\mathcal{W}$-MIP, and Diagram Counterexamples -/

section WMIPAndCounterexamples

private lemma mem_extremePoints_vanderwerffDualBall_of_ellipsoidCap {f : StrongDual ℝ LpOne}
    (hf0 : |f (basisVec 0)| < 1 / 2)
    (hcap : 2 * ((f (basisVec 0)) ^ 2 + vanderwerffTailNorm f ^ 2) = 1) :
    f ∈ vanderwerffDualBall.extremePoints ℝ := by
  have hf0_sq : (f (basisVec 0)) ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith only [hf0, abs_nonneg (f (basisVec 0))]
  have htail_gt : 1 / 2 < vanderwerffTailNorm f := by
    nlinarith only [hcap, hf0_sq, vanderwerffTailNorm_nonneg f]
  have hf_ball : f ∈ vanderwerffDualBall := by
    rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h), hcap, Real.sqrt_one]
  refine ⟨hf_ball, fun g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  let t₀ : ℝ := |f (basisVec 0)| / vanderwerffTailNorm f
  have ht₀_0 : 0 ≤ t₀ := div_nonneg (abs_nonneg _) (by linarith)
  have ht₀_1 : t₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsqrt_t₀ : Real.sqrt ((1 + t₀ ^ 2) / 2) = 1 / (2 * vanderwerffTailNorm f) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    have ht_ne : vanderwerffTailNorm f ≠ 0 := by linarith
    dsimp [t₀]; field_simp [ht_ne]; linarith [sq_abs (f (basisVec 0))]
  let L : StrongDual ℝ LpOne → ℝ := fun g ↦
    2 * (f (basisVec 0) * g (basisVec 0) + vanderwerffTailNorm f * vanderwerffTailNorm g)
  have hL_f : L f = 1 := by dsimp [L]; nlinarith only [hcap]
  have hL_le_psi : ∀ g : StrongDual ℝ LpOne,
      L g ≤ varPsi |g (basisVec 0)| (vanderwerffTailNorm g) t₀ := fun g ↦ by
    rw [varPsi, hsqrt_t₀]
    have hprod : f (basisVec 0) * g (basisVec 0) ≤ |f (basisVec 0)| * |g (basisVec 0)| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have ht_ne : vanderwerffTailNorm f ≠ 0 := by linarith
    have hrhs : (|g (basisVec 0)| * t₀ + vanderwerffTailNorm g) /
        (1 / (2 * vanderwerffTailNorm f)) =
        2 * (|f (basisVec 0)| * |g (basisVec 0)| +
          vanderwerffTailNorm f * vanderwerffTailNorm g) := by dsimp [t₀]; field_simp [ht_ne]
    rw [hrhs]; dsimp [L]; linarith
  have hL_le_one : ∀ {g : StrongDual ℝ LpOne}, g ∈ vanderwerffDualBall → L g ≤ 1 := fun {g} hg ↦
    (hL_le_psi g).trans (vanderwerffDualNorm_le_iff_forall_Icc.mp hg t₀ ⟨ht₀_0, ht₀_1.le⟩)
  have hL_comb : L f ≤ a * L g₁ + b * L g₂ := by
    rw [← hcomb]; dsimp [L]
    have htr := vanderwerffTailNorm_add_le (a • g₁) (b • g₂)
    rw [vanderwerffTailNorm_smul, vanderwerffTailNorm_smul, abs_of_pos ha, abs_of_pos hb] at htr
    simp only [add_apply, smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left htr (vanderwerffTailNorm_nonneg f)]
  have hL1 := hL_le_one hg₁; have hL2 := hL_le_one hg₂
  have hL_g₁ : L g₁ = 1 := by nlinarith only [ha, hb, hab, hL_f, hL_comb, hL1, hL2]
  have hL_g₂ : L g₂ = 1 := by nlinarith only [ha, hb, hab, hL_f, hL_comb, hL1, hL2]
  have hcap_le : ∀ {g : StrongDual ℝ LpOne}, g ∈ vanderwerffDualBall → L g = 1 →
      2 * ((g (basisVec 0)) ^ 2 + vanderwerffTailNorm g ^ 2) ≤ 1 := fun {g} hg hLg ↦ by
    have hle : |g (basisVec 0)| ≤ vanderwerffTailNorm g := by
      by_contra! hlt
      have hstrict := varPsi_lt_add_of_lt (abs_nonneg _) (vanderwerffTailNorm_nonneg g) hlt
        ht₀_0 ht₀_1
      have hgn : |g (basisVec 0)| + vanderwerffTailNorm g ≤ 1 := by
        simpa [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq, not_le.mpr hlt] using hg
      linarith [hL_le_psi g]
    have h := hg
    rw [mem_vanderwerffDualBall_iff, vanderwerffDualNorm_eq, ite_eq_left hle,
      Real.sqrt_le_one] at h
    exact h
  have hq₁ := hcap_le hg₁ hL_g₁; have hq₂ := hcap_le hg₂ hL_g₂
  have h0_id : a * (g₁ (basisVec 0)) ^ 2 + b * (g₂ (basisVec 0)) ^ 2 - (f (basisVec 0)) ^ 2 =
      a * b * (g₁ (basisVec 0) - g₂ (basisVec 0)) ^ 2 := by
    rw [← hcomb]; simp only [add_apply, smul_apply, smul_eq_mul]
    exact convex_sq_sub hab _ _
  have htail_conv : vanderwerffTailNorm f ^ 2 ≤
      a * vanderwerffTailNorm g₁ ^ 2 + b * vanderwerffTailNorm g₂ ^ 2 := by
    have htr : vanderwerffTailNorm f ≤
        a * vanderwerffTailNorm g₁ + b * vanderwerffTailNorm g₂ := by
      rw [← hcomb]; simpa [vanderwerffTailNorm_smul, abs_of_pos ha, abs_of_pos hb] using
        vanderwerffTailNorm_add_le (a • g₁) (b • g₂)
    have hsq := (sq_le_sq₀ (vanderwerffTailNorm_nonneg f) (add_nonneg
      (mul_nonneg ha.le (vanderwerffTailNorm_nonneg g₁))
      (mul_nonneg hb.le (vanderwerffTailNorm_nonneg g₂)))).mpr htr
    have hid := convex_sq_sub hab (vanderwerffTailNorm g₁) (vanderwerffTailNorm g₂)
    have hnn : 0 ≤ a * b * (vanderwerffTailNorm g₁ - vanderwerffTailNorm g₂) ^ 2 := by positivity
    linarith
  have hsum : a * (2 * ((g₁ (basisVec 0)) ^ 2 + vanderwerffTailNorm g₁ ^ 2)) +
      b * (2 * ((g₂ (basisVec 0)) ^ 2 + vanderwerffTailNorm g₂ ^ 2)) ≤ 1 := by
    nlinarith only [ha, hb, hab, hq₁, hq₂]
  have hg0_diff_sq : (g₁ (basisVec 0) - g₂ (basisVec 0)) ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm (by linarith) (by positivity))).resolve_left (mul_pos ha hb).ne'
  have htail_eq : vanderwerffTailNorm (a • g₁ + b • g₂) ^ 2 =
      a * vanderwerffTailNorm g₁ ^ 2 + b * vanderwerffTailNorm g₂ ^ 2 := by
    rw [hcomb]; rw [hg0_diff_sq, mul_zero] at h0_id; linarith
  have heq12 : g₁ = g₂ := ext_of_forall_basisVec fun k ↦ by
    cases k with
    | zero => exact sub_eq_zero.mp (sq_eq_zero_iff.mp hg0_diff_sq)
    | succ n => exact eq_on_succ_of_vanderwerffTailNorm_sq_combo ha hb hab htail_eq n
  rw [← heq12, ← add_smul, hab, one_smul] at hcomb; exact hcomb

private lemma mem_closure_toWeakDual_extremePoints_of_small_ellipsoid {f : StrongDual ℝ LpOne}
    (hf0 : |f (basisVec 0)| < 1 / 2)
    (hcap_le : 2 * ((f (basisVec 0)) ^ 2 + vanderwerffTailNorm f ^ 2) ≤ 1) :
    StrongDual.toWeakDual f ∈ closure (StrongDual.toWeakDual ''
      vanderwerffDualBall.extremePoints ℝ) := by
  have hex_t : ∀ k : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 2,
      2 * ((f (basisVec 0)) ^ 2 + vanderwerffTailNorm (f + t • coordCLM (k + 1)) ^ 2) = 1 := by
    intro k
    let q : ℝ → ℝ := fun t ↦
      2 * ((f (basisVec 0)) ^ 2 + vanderwerffTailNorm (f + t • coordCLM (k + 1)) ^ 2)
    have hq_cont : Continuous q := continuous_const.mul (continuous_const.add
      ((continuous_vanderwerffTailNorm.comp
        (continuous_const.add (continuous_id.smul continuous_const))).pow 2))
    have ht_sq : vanderwerffTailNorm f ^ 2 ≤ 1 := by linarith [sq_nonneg (f (basisVec 0))]
    have hfk_le : |f (basisVec (k + 1))| ≤ 1 := (abs_apply_succ_le_vanderwerffTailNorm f k).trans
      (by nlinarith only [ht_sq, vanderwerffTailNorm_nonneg f])
    have heval : (f + (2 : ℝ) • coordCLM (k + 1)) (basisVec (k + 1)) =
        f (basisVec (k + 1)) + 2 := by simp [coordCLM_basisVec_self]
    have hge1 : 1 ≤ |(f + (2 : ℝ) • coordCLM (k + 1)) (basisVec (k + 1))| := by
      rw [heval]; linarith [abs_le.mp hfk_le, le_abs_self (f (basisVec (k + 1)) + 2)]
    have ht2 := hge1.trans (abs_apply_succ_le_vanderwerffTailNorm _ k)
    exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hq_cont.continuousOn
      ⟨by simpa [q] using hcap_le, by dsimp [q]; nlinarith only [ht2, sq_nonneg (f (basisVec 0))]⟩
  choose t ht_mem ht_eq using hex_t
  let seq : ℕ → StrongDual ℝ LpOne := fun k ↦ f + t k • coordCLM (k + 1)
  have hseq_ext : ∀ k : ℕ, seq k ∈ vanderwerffDualBall.extremePoints ℝ := fun k ↦ by
    have h0_eq : seq k (basisVec 0) = f (basisVec 0) := by
      simp [seq, coordCLM_basisVec_ne (Nat.succ_ne_zero k)]
    exact mem_extremePoints_vanderwerffDualBall_of_ellipsoidCap (h0_eq ▸ hf0)
      (by rw [h0_eq]; exact ht_eq k)
  have htend : Tendsto (fun k : ℕ ↦ StrongDual.toWeakDual (seq k)) atTop
      (𝓝 (StrongDual.toWeakDual f)) :=
    (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ LpOne)
      (fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ LinearMap.congr_fun h x)).mpr fun x ↦ by
      change Tendsto (fun k : ℕ ↦ f x + t k * x (k + 1)) atTop (𝓝 (f x))
      have h0 : Tendsto (fun k : ℕ ↦ t k * x (k + 1)) atTop (𝓝 0) :=
        squeeze_zero_norm (a := fun k : ℕ ↦ 2 * ‖x (k + 1)‖)
          (fun k ↦ by
            rw [norm_mul, Real.norm_eq_abs (t k), abs_of_nonneg (ht_mem k).1]
            exact mul_le_mul_of_nonneg_right (ht_mem k).2 (norm_nonneg (x (k + 1))))
          (by simpa only [Function.comp_def, mul_zero] using
            ((lp.hasSum_norm_one x).summable.tendsto_atTop_zero.comp
              (tendsto_add_atTop_nat 1)).const_mul 2)
      simpa using (tendsto_const_nhds (x := f x)).add h0
  exact mem_closure_of_tendsto htend
    (Filter.Eventually.of_forall fun k ↦ mem_image_of_mem _ (hseq_ext k))

/-- In `VanderwerffSpace`, the cone generated by extreme points of $B(X^*)$ is
$\tau_{\mathcal{K}}$-dense in $X^*$. -/
theorem dense_compatTopology_compactSubsets_coneGen_extremePoints_vanderwerffSpace :
    @Dense _ (compatTopology (compactSubsets VanderwerffSpace))
      (coneGen ((Metric.closedBall (0 : StrongDual ℝ VanderwerffSpace) 1).extremePoints ℝ)) := by
  let E_ext : Set (StrongDual ℝ VanderwerffSpace) :=
    (Metric.closedBall (0 : StrongDual ℝ VanderwerffSpace) 1).extremePoints ℝ
  have hE_bdd : Bornology.IsBounded E_ext := Metric.isBounded_closedBall.subset extremePoints_subset
  have hsmall : ∀ g : StrongDual ℝ VanderwerffSpace, ‖vanderwerffDualEquiv g‖ ≤ 1 / 4 →
      g ∈ @closure _ (compatTopology (compactSubsets VanderwerffSpace)) E_ext := fun g hg ↦ by
    let f := vanderwerffDualEquiv g
    have hf0 : |f (basisVec 0)| < 1 / 2 :=
      lt_of_le_of_lt ((abs_apply_basisVec_le f 0).trans hg) (by norm_num)
    have h0sq : (f (basisVec 0)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      sq_le_sq.mpr (((abs_apply_basisVec_le f 0).trans hg).trans_eq (by norm_num))
    have htsq : vanderwerffTailNorm f ^ 2 ≤ 2 * (1 / 4 : ℝ) ^ 2 := by
      have htr := (vanderwerffTailNorm_le_sqrt_two_mul_norm f).trans
        (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg 2))
      have hsq := (sq_le_sq₀ (vanderwerffTailNorm_nonneg f) (by positivity)).mpr htr
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    have hcl_f := mem_closure_toWeakDual_extremePoints_of_small_ellipsoid hf0 (by linarith)
    have himg := mem_image_of_mem vanderwerffWeakDualHomeomorph.symm hcl_f
    rw [vanderwerffWeakDualHomeomorph.symm.image_closure,
      vanderwerffWeakDualHomeomorph.symm_apply_eq.mpr
        (vanderwerffWeakDualHomeomorph_toWeakDual g).symm,
      ← image_vanderwerffDualEquiv_extremePoints, ← Set.image_comp, ← Set.image_comp] at himg
    have hcomp : ((vanderwerffWeakDualHomeomorph.symm ∘ StrongDual.toWeakDual) ∘
        vanderwerffDualEquiv) = StrongDual.toWeakDual := rfl
    rw [hcomp] at himg
    exact (mem_closure_compatTopology_compactSubsets_iff_weakStar_of_isBounded hE_bdd).mpr himg
  intro h
  let c : ℝ := 4 * ‖vanderwerffDualEquiv h‖ + 1
  have hc_pos : 0 < c := by positivity
  let g : StrongDual ℝ VanderwerffSpace := c⁻¹ • h
  have hg_norm : ‖vanderwerffDualEquiv g‖ ≤ 1 / 4 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      inv_mul_le_iff₀ hc_pos]; dsimp [c]; linarith
  have hg_cl := (mem_closure_compatTopology_iff isCompatibleClass_compactSubsets).mp
    (hsmall g hg_norm)
  rw [mem_closure_compatTopology_iff isCompatibleClass_compactSubsets]
  intro C hC ε hε
  obtain ⟨e₀, he₀, he₀_ball⟩ := hg_cl C hC (ε / c) (div_pos hε hc_pos)
  refine ⟨c • e₀, mem_coneGen_iff.mpr ⟨c, hc_pos.le, e₀, he₀, rfl⟩, ?_⟩
  rw [mem_dualSetBall_iff, show h - c • e₀ = c • (g - e₀) by
    dsimp [g]; rw [smul_sub, smul_inv_smul₀ hc_pos.ne'],
    dualSetSeminorm_smul_right, abs_of_pos hc_pos]
  exact (mul_lt_mul_of_pos_left (mem_dualSetBall_iff.mp he₀_ball) hc_pos).trans_eq
    (mul_div_cancel₀ ε hc_pos.ne')

/-- `VanderwerffSpace` has the $\mathcal{K}$-Mazur intersection property (`compactSubsets`). -/
theorem hasCMIP_compactSubsets_vanderwerffSpace :
    HasCMIP VanderwerffSpace (compactSubsets VanderwerffSpace) := by
  have hd_dent : @Dense _ (compatTopology (compactSubsets VanderwerffSpace))
      (coneGen {f : StrongDual ℝ VanderwerffSpace |
        IsCDentingPoint (compactSubsets VanderwerffSpace) f}) := by
    let _ : TopologicalSpace (StrongDual ℝ VanderwerffSpace) :=
      compatTopology (compactSubsets VanderwerffSpace)
    exact dense_compatTopology_compactSubsets_coneGen_extremePoints_vanderwerffSpace.mono
      (coneGen_mono fun _ he ↦ isCDentingPoint_compactSubsets_of_mem_extremePoints he)
  exact hasCMIP_of_exists_disjoint_closedBall isCompatibleClass_compactSubsets
    (exists_disjoint_closedBall_of_dense_coneGen_asympSupportSet isCompatibleClass_compactSubsets
      (dense_coneGen_asympSupportSet_of_dense_coneGen_isCDentingPoint
        isCompatibleClass_compactSubsets hd_dent))

/-- `VanderwerffSpace` has the $\mathcal{F}$-Mazur intersection property (`finiteDimSubsets`). -/
theorem hasCMIP_finiteDimSubsets_vanderwerffSpace :
    HasCMIP VanderwerffSpace (finiteDimSubsets VanderwerffSpace) :=
  hasCMIP_compactSubsets_vanderwerffSpace.mono_anti finiteDimSubsets_subset_compactSubsets

/-- By Schur's property on $\ell^1(\mathbb{N})$, relatively weakly compact and relatively
norm-compact subsets coincide in `VanderwerffSpace`. -/
theorem weakCompactSubsets_vanderwerffSpace_eq_compactSubsets :
    weakCompactSubsets VanderwerffSpace = compactSubsets VanderwerffSpace := by
  refine Subset.antisymm ?_ compactSubsets_subset_weakCompactSubsets
  rintro A ⟨W, hW_wcpt, hAW⟩
  refine ⟨W, isCompact_iff_isSeqCompact.mpr fun u hu ↦ ?_, hAW⟩
  obtain ⟨_, ⟨x, hxW, rfl⟩, σ, hσ, hlim⟩ :=
    (TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hW_wcpt)
      (fun n ↦ mem_image_of_mem (toWeakSpace ℝ VanderwerffSpace) (hu n))
  have hlim_lp : Tendsto (fun n ↦ toWeakSpace ℝ LpOne (vanderwerffSpaceEquiv (u (σ n)))) atTop
      (𝓝 (toWeakSpace ℝ LpOne (vanderwerffSpaceEquiv x))) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun F ↦
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim
        (F.comp vanderwerffSpaceEquiv.toContinuousLinearMap)
  refine ⟨x, hxW, σ, hσ, ?_⟩
  have hconv := (vanderwerffSpaceEquiv.symm.continuous.tendsto (vanderwerffSpaceEquiv x)).comp
    (lp.tendsto_of_tendsto_toWeakSpace_one hlim_lp)
  simpa only [Function.comp_def, vanderwerffSpaceEquiv.symm_apply_apply] using hconv

/-- `VanderwerffSpace` has the $\mathcal{W}$-Mazur intersection property
(`weakCompactSubsets`). -/
theorem hasCMIP_weakCompactSubsets_vanderwerffSpace :
    HasCMIP VanderwerffSpace (weakCompactSubsets VanderwerffSpace) := by
  rw [weakCompactSubsets_vanderwerffSpace_eq_compactSubsets]
  exact hasCMIP_compactSubsets_vanderwerffSpace

/-- There exists a nontrivial separable real Banach space that has the $\mathcal{W}$-MIP
(`weakCompactSubsets`) but fails the strong $\mathcal{K}$-MIP (`compactSubsets`). -/
theorem exists_banach_hasCMIP_weakCompact_and_not_hasStrongCMIP_compact :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ TopologicalSpace.SeparableSpace X ∧
      HasCMIP X (weakCompactSubsets X) ∧ ¬ HasStrongCMIP X (compactSubsets X) :=
  ⟨VanderwerffSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasCMIP_weakCompactSubsets_vanderwerffSpace,
    not_hasStrongCMIP_compactSubsets_vanderwerffSpace⟩

/-- There exists a nontrivial separable real Banach space that has the $\mathcal{K}$-MIP
(`compactSubsets`) but fails the strong $\mathcal{K}$-MIP (`compactSubsets`). -/
theorem exists_banach_hasCMIP_compact_and_not_hasStrongCMIP_compact :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ TopologicalSpace.SeparableSpace X ∧
      HasCMIP X (compactSubsets X) ∧ ¬ HasStrongCMIP X (compactSubsets X) :=
  ⟨VanderwerffSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasCMIP_compactSubsets_vanderwerffSpace,
    not_hasStrongCMIP_compactSubsets_vanderwerffSpace⟩

/-- There exists a nontrivial separable real Banach space that has the $\mathcal{W}$-MIP
(`weakCompactSubsets`) but fails the classical MIP (`boundedSubsets`). -/
theorem exists_banach_hasCMIP_weakCompact_and_not_hasCMIP_bounded :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ Nontrivial X ∧ TopologicalSpace.SeparableSpace X ∧
      HasCMIP X (weakCompactSubsets X) ∧ ¬ HasCMIP X (boundedSubsets X) :=
  ⟨VanderwerffSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hasCMIP_weakCompactSubsets_vanderwerffSpace,
    not_hasCMIP_boundedSubsets_vanderwerffSpace⟩

end WMIPAndCounterexamples

end Papers.arxiv_2301_01974
