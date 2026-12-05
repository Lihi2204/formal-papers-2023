module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Lattice Geometry, Periodic Truncations, DNLS Operators, and Weighted Sequence Spaces

Foundational carriers, operators, and sequence spaces for the infinite discrete nonlinear
Schrödinger equation (DNLS) on `ℤ^d` and its `(2L + 1)`-periodic finite-box approximations, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06325.latticeInfNorm`, `Papers.arxiv_2303_06325.japaneseBracket`,
  `Papers.arxiv_2303_06325.latticeBall` — `ℓ^∞` lattice norm, regularized norm `⟨x⟩`, and
  closed `ℓ^∞` lattice balls on `ℤ^d`.
* `Papers.arxiv_2303_06325.HasInteractionRange`,
  `Papers.arxiv_2303_06325.standardDiscreteLaplacian` — finite-range condition on the hopping
  potential and the standard discrete Laplacian on `ℤ^d`.
* `Papers.arxiv_2303_06325.PeriodicBox`, `Papers.arxiv_2303_06325.torusEmbed`,
  `Papers.arxiv_2303_06325.torusInfNorm`, `Papers.arxiv_2303_06325.truncPeriodic`,
  `Papers.arxiv_2303_06325.embedPeriodic` — periodic lattice `Λ_L` of side length `2L + 1` and
  truncation/periodic-extension operators.
* `Papers.arxiv_2303_06325.dnlsRHS`, `Papers.arxiv_2303_06325.dnlsSecondOrder`,
  `Papers.arxiv_2303_06325.IsSolution`, `Papers.arxiv_2303_06325.finiteDnlsRHS`,
  `Papers.arxiv_2303_06325.IsFiniteSolution`, `Papers.arxiv_2303_06325.finiteParticleNumber`,
  `Papers.arxiv_2303_06325.finiteHamiltonian` — first- and second-order DNLS evolution
  polynomials, infinite and finite Cauchy problems, particle number, and Hamiltonian energy.
* `Papers.arxiv_2303_06325.weightedSpace`, `Papers.arxiv_2303_06325.weightedNorm`,
  `Papers.arxiv_2303_06325.expSpace`, `Papers.arxiv_2303_06325.expNorm`,
  `Papers.arxiv_2303_06325.powerLawSpace`, `Papers.arxiv_2303_06325.powerLawNorm` — weighted
  `ℓ^∞` sequence spaces `X_Φ`, `U_q`, and `X_p` and their embeddings.

## Source correspondence

* `arXiv:2303.06325v1`, Section 1: equations `eq:NLS`, `eqdef:standard-discrete-laplacian`,
  `eq:NLS-finite`.
* `arXiv:2303.06325v1`, Section 2 (`sec:setup-and-problem-statement`): equations
  `problem:DNLS-finite-cauchy`, `problem:DNLS-cauchy`, `eq:finite-hamiltonian`, Definition 2.1
  (`def:solution-to-DNLS`), Assumption 2.2, `Trunc_L` / `Embed_L`, local polynomials `G_x` and
  `P^x`, Definition 2.3, Definition 2.4 (`def:exponentially-bounded-seq`), and Definition 2.5
  (`def:power-law-bounded-seq`).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex Filter Set

namespace Papers.arxiv_2303_06325

/-! ### Lattice norms, balls, and summability on `ℤ^d` -/

/-- The `ℓ^∞` norm `|x|_∞ = max_i |x_i|` of a lattice point `x ∈ ℤ^d`, valued in `ℕ`. -/
def latticeInfNorm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (x i).natAbs

theorem latticeInfNorm_def {d : ℕ} :
    latticeInfNorm (d := d) = fun x ↦ Finset.univ.sup fun i ↦ (x i).natAbs := by rfl

@[simp]
theorem latticeInfNorm_zero (d : ℕ) : latticeInfNorm (0 : Fin d → ℤ) = 0 := by
  simp [latticeInfNorm]

@[simp]
theorem latticeInfNorm_neg {d : ℕ} (x : Fin d → ℤ) :
    latticeInfNorm (-x) = latticeInfNorm x := by
  simp [latticeInfNorm]

theorem latticeInfNorm_le_iff {d : ℕ} (x : Fin d → ℤ) (k : ℕ) :
    latticeInfNorm x ≤ k ↔ ∀ i, (x i).natAbs ≤ k :=
  Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

theorem natAbs_le_latticeInfNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (x i).natAbs ≤ latticeInfNorm x :=
  (latticeInfNorm_le_iff x (latticeInfNorm x)).mp le_rfl i

theorem abs_cast_le_latticeInfNorm {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    |(x i : ℝ)| ≤ (latticeInfNorm x : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast natAbs_le_latticeInfNorm x i

@[simp]
theorem latticeInfNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℤ) :
    latticeInfNorm x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, latticeInfNorm_le_iff]
  simp [funext_iff]

theorem latticeInfNorm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    latticeInfNorm (x + y) ≤ latticeInfNorm x + latticeInfNorm y := by
  rw [latticeInfNorm_le_iff]
  intro i
  exact (Int.natAbs_add_le (x i) (y i)).trans
    (Nat.add_le_add (natAbs_le_latticeInfNorm x i) (natAbs_le_latticeInfNorm y i))

theorem latticeInfNorm_sub_comm {d : ℕ} (x y : Fin d → ℤ) :
    latticeInfNorm (x - y) = latticeInfNorm (y - x) := by
  rw [← latticeInfNorm_neg (x - y), neg_sub]

/-- Closed `ℓ^∞` ball `{y ∈ ℤ^d : |x - y|_∞ ≤ R}` centered at `x` with integer radius `R`. -/
def latticeBall (d : ℕ) (x : Fin d → ℤ) (R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))

theorem latticeBall_def (d : ℕ) (x : Fin d → ℤ) (R : ℕ) :
    latticeBall d x R = Fintype.piFinset fun i ↦ Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ)) := by
  rfl

@[simp]
theorem mem_latticeBall_iff {d : ℕ} {x y : Fin d → ℤ} {R : ℕ} :
    y ∈ latticeBall d x R ↔ latticeInfNorm (x - y) ≤ R := by
  rw [latticeBall, Fintype.mem_piFinset, latticeInfNorm_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.mem_Icc, Pi.sub_apply]
  omega

theorem self_mem_latticeBall {d : ℕ} (x : Fin d → ℤ) (R : ℕ) :
    x ∈ latticeBall d x R := by
  simp

theorem latticeBall_nonempty {d : ℕ} (x : Fin d → ℤ) (R : ℕ) :
    (latticeBall d x R).Nonempty :=
  ⟨x, self_mem_latticeBall x R⟩

@[simp]
theorem card_latticeBall (d : ℕ) (x : Fin d → ℤ) (R : ℕ) :
    (latticeBall d x R).card = (2 * R + 1) ^ d := by
  rw [latticeBall, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))).card = 2 * R + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [hcard]

/-- The regularized Euclidean norm (Japanese bracket) `⟨x⟩ = (1 + ∑_i x_i^2)^{1/2}` on `ℤ^d`. -/
noncomputable def japaneseBracket {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin d, (x i : ℝ) ^ 2)

theorem japaneseBracket_def {d : ℕ} (x : Fin d → ℤ) :
    japaneseBracket x = Real.sqrt (1 + ∑ i : Fin d, (x i : ℝ) ^ 2) := by rfl

@[simp]
theorem japaneseBracket_zero (d : ℕ) : japaneseBracket (0 : Fin d → ℤ) = 1 := by
  simp [japaneseBracket]

@[simp]
theorem japaneseBracket_neg {d : ℕ} (x : Fin d → ℤ) :
    japaneseBracket (-x) = japaneseBracket x := by
  simp [japaneseBracket]

theorem one_le_japaneseBracket {d : ℕ} (x : Fin d → ℤ) : 1 ≤ japaneseBracket x := by
  rw [japaneseBracket, Real.one_le_sqrt]
  have hsum : 0 ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem japaneseBracket_pos {d : ℕ} (x : Fin d → ℤ) : 0 < japaneseBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_japaneseBracket x)

theorem sq_japaneseBracket {d : ℕ} (x : Fin d → ℤ) :
    japaneseBracket x ^ 2 = 1 + ∑ i : Fin d, (x i : ℝ) ^ 2 := by
  rw [japaneseBracket, Real.sq_sqrt]
  have hsum : 0 ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem japaneseBracket_le_sqrt {d : ℕ} (x : Fin d → ℤ) :
    japaneseBracket x ≤ Real.sqrt (1 + (d : ℝ) * (latticeInfNorm x : ℝ) ^ 2) := by
  rw [japaneseBracket]
  apply Real.sqrt_le_sqrt
  have hsum : ∑ i : Fin d, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, (latticeInfNorm x : ℝ) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cast_le_latticeInfNorm x i) 2
  simpa using hsum

theorem japaneseBracket_mono_coord {d : ℕ} {x y : Fin d → ℤ}
    (h : ∀ i, (x i).natAbs ≤ (y i).natAbs) :
    japaneseBracket x ≤ japaneseBracket y := by
  rw [japaneseBracket, japaneseBracket]
  apply Real.sqrt_le_sqrt
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
  have hi : |(x i : ℝ)| ≤ |(y i : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h i
  rw [← sq_abs (x i : ℝ), ← sq_abs (y i : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) hi 2

theorem japaneseBracket_add_le {d : ℕ} (x y : Fin d → ℤ) :
    japaneseBracket (x + y) ≤ japaneseBracket x * (1 + Real.sqrt d * (latticeInfNorm y : ℝ)) := by
  have hcs : ∑ i : Fin d, (x i : ℝ) * (y i : ℝ) ≤
      Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2) * Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) := by
    calc ∑ i : Fin d, (x i : ℝ) * (y i : ℝ)
        ≤ ∑ i : Fin d, |(x i : ℝ)| * |(y i : ℝ)| :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ Real.sqrt (∑ i : Fin d, |(x i : ℝ)| ^ 2) *
            Real.sqrt (∑ i : Fin d, |(y i : ℝ)| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |(x i : ℝ)|) (fun i ↦ |(y i : ℝ)|)
      _ = Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2) *
            Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) := by simp [sq_abs]
  have hsub : japaneseBracket (x + y) ≤
      japaneseBracket x + Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) := by
    have hpos : 0 ≤ japaneseBracket x + Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) :=
      add_nonneg (japaneseBracket_pos x).le (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hpos, japaneseBracket]
    apply Real.sqrt_le_sqrt
    have hx_le : Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2) ≤ japaneseBracket x :=
      Real.sqrt_le_sqrt (by linarith)
    have hmul : Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2) * Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) ≤
        japaneseBracket x * Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hx_le (Real.sqrt_nonneg _)
    have hexp : 1 + ∑ i : Fin d, ((x + y) i : ℝ) ^ 2 =
        1 + ∑ i : Fin d, (x i : ℝ) ^ 2 + ∑ i : Fin d, (y i : ℝ) ^ 2 +
          2 * ∑ i : Fin d, (x i : ℝ) * (y i : ℝ) := by
      have hpt : ∀ i : Fin d, ((x + y) i : ℝ) ^ 2 =
          (x i : ℝ) ^ 2 + (y i : ℝ) ^ 2 + 2 * ((x i : ℝ) * (y i : ℝ)) := by
        intro i; simp [Pi.add_apply]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsq_y : Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) ^ 2 = ∑ i : Fin d, (y i : ℝ) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [sq_japaneseBracket x]
  have hy_le : Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2) ≤ Real.sqrt d * (latticeInfNorm y : ℝ) := by
    have h1 : ∑ i : Fin d, (y i : ℝ) ^ 2 ≤ (d : ℝ) * (latticeInfNorm y : ℝ) ^ 2 := by
      calc ∑ i : Fin d, (y i : ℝ) ^ 2
          ≤ ∑ _i : Fin d, (latticeInfNorm y : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_cast_le_latticeInfNorm y i) 2
        _ = (d : ℝ) * (latticeInfNorm y : ℝ) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, (y i : ℝ) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * (latticeInfNorm y : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt d * (latticeInfNorm y : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (Nat.cast_nonneg _)]
  have h1le := one_le_japaneseBracket x
  have hnn : 0 ≤ Real.sqrt d * (latticeInfNorm y : ℝ) := by positivity
  nlinarith

private lemma summable_pi_prod_int {d : ℕ} {g : ℤ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg : Summable g) :
    Summable fun x : Fin d → ℤ ↦ ∏ i : Fin d, g (x i) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    rw [← e.summable_iff]
    change Summable fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), g (e p i)
    have hprod : (fun p : ℤ × (Fin d → ℤ) ↦ ∏ i : Fin (d + 1), g (e p i)) =
        fun p ↦ g p.1 * ∏ i : Fin d, g (p.2 i) := by
      ext ⟨a, y⟩
      simp [e, Fin.prod_univ_succ]
    rw [hprod]
    exact hg.mul_of_nonneg ih hg0 (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _)

/-- Exponentially decaying functions of `latticeInfNorm` are summable over `ℤ^d` for `a > 0`. -/
theorem summable_exp_neg_latticeInfNorm {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable fun x : Fin d → ℤ ↦ Real.exp (-a * (latticeInfNorm x : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Summable.of_finite
  · have had : 0 < a / (d : ℝ) := div_pos ha (Nat.cast_pos.mpr hd)
    have h1d : Summable fun n : ℤ ↦ Real.exp (-(a / (d : ℝ)) * |(n : ℝ)|) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hnat : Summable fun n : ℕ ↦ (Real.exp (-(a / (d : ℝ)))) ^ n :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine ⟨hnat.congr fun n ↦ ?_, hnat.congr fun n ↦ ?_⟩
      · rw [← Real.exp_nat_mul]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        simp [abs_of_nonneg hn, mul_comm]
      · rw [← Real.exp_nat_mul]
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        simp [abs_of_nonneg hn, mul_comm]
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_)
      (summable_pi_prod_int (fun _ ↦ (Real.exp_pos _).le) h1d)
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i : Fin d, |(x i : ℝ)| ≤ (d : ℝ) * (latticeInfNorm x : ℝ) := by
      calc ∑ i : Fin d, |(x i : ℝ)|
          ≤ ∑ _i : Fin d, (latticeInfNorm x : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ abs_cast_le_latticeInfNorm x i
        _ = (d : ℝ) * (latticeInfNorm x : ℝ) := by simp
    have hrew : ∑ i : Fin d, -(a / (d : ℝ)) * |(x i : ℝ)| =
        -(a / (d : ℝ)) * ∑ i : Fin d, |(x i : ℝ)| := by
      rw [Finset.mul_sum]
    rw [hrew]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hle : (a / (d : ℝ)) * ∑ i : Fin d, |(x i : ℝ)| ≤ a * (latticeInfNorm x : ℝ) := by
      calc (a / (d : ℝ)) * ∑ i : Fin d, |(x i : ℝ)|
          ≤ (a / (d : ℝ)) * ((d : ℝ) * (latticeInfNorm x : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum had.le
        _ = a * (latticeInfNorm x : ℝ) := by field_simp
    linarith

/-- Exponentially damped polynomial weights are summable over `ℤ^d` for `a > 0` and `p : ℝ`. -/
theorem summable_exp_neg_mul_rpow_latticeInfNorm {d : ℕ} {a p : ℝ} (ha : 0 < a) :
    Summable fun x : Fin d → ℤ ↦
      Real.exp (-a * (latticeInfNorm x : ℝ)) *
        (1 + Real.sqrt d * (latticeInfNorm x : ℝ)) ^ p := by
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge (max p 0)
  have hpm : p ≤ (m : ℝ) := (le_max_left p 0).trans hm
  let δ : ℝ := a / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let C : ℝ := (1 + Real.sqrt d / δ) ^ m
  have hsum_half : Summable fun x : Fin d → ℤ ↦
      C * Real.exp (-(a / 2) * (latticeInfNorm x : ℝ)) :=
    (summable_exp_neg_latticeInfNorm (half_pos ha)).mul_left C
  refine Summable.of_nonneg_of_le
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) p))
    (fun x ↦ ?_) hsum_half
  set v : ℝ := (latticeInfNorm x : ℝ)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hu1 : 1 ≤ 1 + Real.sqrt d * v := by
    have : 0 ≤ Real.sqrt d * v := by positivity
    linarith
  have hpow : (1 + Real.sqrt d * v) ^ p ≤ (1 + Real.sqrt d * v) ^ m := by
    calc (1 + Real.sqrt d * v) ^ p
        ≤ (1 + Real.sqrt d * v) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hpm
      _ = (1 + Real.sqrt d * v) ^ m := Real.rpow_natCast _ m
  have hlin : 1 + Real.sqrt d * v ≤ (1 + Real.sqrt d / δ) * Real.exp (δ * v) := by
    have h1 : 1 + Real.sqrt d * v ≤ (1 + Real.sqrt d / δ) * (1 + δ * v) := by
      have hdiv : (Real.sqrt d / δ) * (δ * v) = Real.sqrt d * v := by
        field_simp [hδ.ne']
      have hnn : 0 ≤ Real.sqrt d / δ := by positivity
      have hdv : 0 ≤ δ * v := by positivity
      nlinarith
    have h2 : 1 + δ * v ≤ Real.exp (δ * v) := by linarith [Real.add_one_le_exp (δ * v)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hm_exp : (1 + Real.sqrt d * v) ^ m ≤ C * Real.exp ((a / 2) * v) := by
    calc (1 + Real.sqrt d * v) ^ m
        ≤ ((1 + Real.sqrt d / δ) * Real.exp (δ * v)) ^ m :=
          pow_le_pow_left₀ (by positivity) hlin m
      _ = C * Real.exp (((m : ℝ) * δ) * v) := by
          dsimp [C]
          rw [mul_pow, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ C * Real.exp ((a / 2) * v) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hle : (m : ℝ) * δ ≤ a / 2 := by
            dsimp [δ]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            linarith
          exact mul_le_mul_of_nonneg_right hle hv
  calc Real.exp (-a * v) * (1 + Real.sqrt d * v) ^ p
      ≤ Real.exp (-a * v) * (1 + Real.sqrt d * v) ^ m :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ ≤ Real.exp (-a * v) * (C * Real.exp ((a / 2) * v)) :=
        mul_le_mul_of_nonneg_left hm_exp (Real.exp_pos _).le
    _ = C * (Real.exp (-a * v) * Real.exp ((a / 2) * v)) := by ring
    _ = C * Real.exp (-(a / 2) * v) := by
        rw [← Real.exp_add]
        ring_nf

private lemma prod_one_add_le_pow {d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i : Fin d, (1 + f i)) ≤ (1 + ∑ i : Fin d, f i) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have htail : ∏ i : Fin d, (1 + f i.succ) ≤ (1 + ∑ i : Fin d, f i.succ) ^ d :=
      ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hf0 : 0 ≤ f 0 := hf 0
    have hsum_nn : 0 ≤ ∑ i : Fin d, f i.succ := Finset.sum_nonneg fun i _ ↦ hf i.succ
    have hstep1 : (1 + f 0) * ∏ i : Fin d, (1 + f i.succ) ≤
        (1 + f 0) * (1 + ∑ i : Fin d, f i.succ) ^ d :=
      mul_le_mul_of_nonneg_left htail (by linarith)
    have hstep2 : (1 + f 0) * (1 + ∑ i : Fin d, f i.succ) ^ d ≤
        (1 + (f 0 + ∑ i : Fin d, f i.succ)) ^ (d + 1) := by
      rw [pow_succ']
      refine mul_le_mul (by linarith) ?_ (pow_nonneg (by linarith) d) (by linarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith) d
    exact hstep1.trans hstep2

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Inverse powers `⟨x⟩^{-s}` of the Japanese bracket are summable over `ℤ^d` when `s > d`. -/
theorem summable_japaneseBracket_rpow_neg {d : ℕ} [NeZero d] {s : ℝ} (hs : (d : ℝ) < s) :
    Summable fun x : Fin d → ℤ ↦ japaneseBracket x ^ (-s) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsd : 1 < s / (d : ℝ) := (one_lt_div hd_pos).mpr hs
  let q : ℝ := s / (2 * (d : ℝ))
  have hs_pos : 0 < s := hd_pos.trans hs
  have hq_pos : 0 < q := div_pos hs_pos (mul_pos two_pos hd_pos)
  have h1d : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-q) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-q) := by
      rw [← summable_nat_add_iff 1]
      have hp : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (s / (d : ℝ)))⁻¹ :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hsd)
      refine Summable.of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (by positivity) (-q)) (fun n ↦ ?_) hp
      set u : ℝ := ((n + 1 : ℕ) : ℝ)
      have hu : 0 < u := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h1 : (1 + u ^ 2) ^ (-q) ≤ (u ^ 2) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu) (by linarith) (by linarith)
      have h2 : (u ^ 2) ^ (-q) = (u ^ (s / (d : ℝ)))⁻¹ := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
        congr 1
        dsimp [q]
        field_simp [hd_pos.ne']
      exact h1.trans_eq h2
    refine ⟨hnat.congr fun _ ↦ by simp, hnat.congr fun _ ↦ by simp⟩
  refine Summable.of_nonneg_of_le
    (fun x ↦ Real.rpow_nonneg (japaneseBracket_pos x).le (-s)) (fun x ↦ ?_)
    (summable_pi_prod_int (fun _ ↦ Real.rpow_nonneg (by positivity) (-q)) h1d)
  have hprod_le : ∏ i : Fin d, (1 + (x i : ℝ) ^ 2) ≤ (1 + ∑ i : Fin d, (x i : ℝ) ^ 2) ^ d :=
    prod_one_add_le_pow (fun i ↦ (x i : ℝ) ^ 2) (fun _ ↦ sq_nonneg _)
  have hprod_pos : 0 < ∏ i : Fin d, (1 + (x i : ℝ) ^ 2) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hrpow_le : ((1 + ∑ i : Fin d, (x i : ℝ) ^ 2) ^ d) ^ (-q) ≤
      (∏ i : Fin d, (1 + (x i : ℝ) ^ 2)) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (by linarith)
  have hlhs : japaneseBracket x ^ (-s) = ((1 + ∑ i : Fin d, (x i : ℝ) ^ 2) ^ d) ^ (-q) := by
    have hbase : 0 < 1 + ∑ i : Fin d, (x i : ℝ) ^ 2 := by
      have : 0 ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le,
      ← Real.rpow_natCast _ d, ← Real.rpow_mul hbase.le]
    congr 1
    dsimp [q]
    field_simp [hd_pos.ne']
  have hrhs : (∏ i : Fin d, (1 + (x i : ℝ) ^ 2)) ^ (-q) =
      ∏ i : Fin d, (1 + (x i : ℝ) ^ 2) ^ (-q) :=
    prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ by positivity) (-q)
  exact (hlhs.trans_le hrpow_le).trans_eq hrhs

/-! ### Hopping potentials and the standard discrete Laplacian -/

/-- A hopping potential `α : ℤ^d → ℝ` has finite interaction range `ℓ` if `α(x) = 0` whenever
`|x|_∞ > ℓ`. -/
def HasInteractionRange {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ x : Fin d → ℤ, ℓ < latticeInfNorm x → α x = 0

@[simp]
theorem hasInteractionRange_iff {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) :
    HasInteractionRange ℓ α ↔ ∀ x : Fin d → ℤ, ℓ < latticeInfNorm x → α x = 0 := by rfl

theorem HasInteractionRange.mono {d : ℕ} {ℓ₁ ℓ₂ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (h : HasInteractionRange ℓ₁ α) (hℓ : ℓ₁ ≤ ℓ₂) : HasInteractionRange ℓ₂ α :=
  fun x hx ↦ h x (lt_of_le_of_lt hℓ hx)

theorem HasInteractionRange.of_ge {d : ℕ} {ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (h : ∀ x : Fin d → ℤ, ℓ ≤ latticeInfNorm x → α x = 0) : HasInteractionRange ℓ α :=
  fun x hx ↦ h x hx.le

/-- Sup-norm bound `‖α‖_∞ = sup_{|z|_∞ ≤ ℓ} |α(z)|` of a finite-range hopping potential. -/
def hoppingSupNorm {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) : ℝ :=
  (latticeBall d 0 ℓ).sup' (latticeBall_nonempty 0 ℓ) fun z ↦ |α z|

theorem hoppingSupNorm_nonneg {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) :
    0 ≤ hoppingSupNorm ℓ α := by
  have h0 : (0 : Fin d → ℤ) ∈ latticeBall d 0 ℓ := self_mem_latticeBall 0 ℓ
  exact (abs_nonneg (α 0)).trans (Finset.le_sup' (fun z ↦ |α z|) h0)

theorem abs_apply_le_hoppingSupNorm {d : ℕ} {ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (z : Fin d → ℤ) :
    |α z| ≤ hoppingSupNorm ℓ α := by
  by_cases hz : latticeInfNorm z ≤ ℓ
  · have hmem : z ∈ latticeBall d 0 ℓ := by simpa using hz
    exact Finset.le_sup' (fun w ↦ |α w|) hmem
  · rw [hα z (Nat.lt_of_not_ge hz), abs_zero]
    exact hoppingSupNorm_nonneg ℓ α

/-- `ℓ^1(ℤ^d)` norm `∑_{z : |z|_∞ ≤ ℓ} |α(z)|` of a hopping potential of range `ℓ`. -/
def hoppingL1Norm {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ z ∈ latticeBall d 0 ℓ, |α z|

theorem hoppingL1Norm_nonneg {d : ℕ} (ℓ : ℕ) (α : (Fin d → ℤ) → ℝ) :
    0 ≤ hoppingL1Norm ℓ α :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The standard discrete Laplacian hopping potential
`α(y) = 1_{|y|_∞ = 0} - (1 / (2d)) 1_{|y|_∞ = 1}` on `ℤ^d`. -/
noncomputable def standardDiscreteLaplacian (d : ℕ) (y : Fin d → ℤ) : ℝ :=
  (if latticeInfNorm y = 0 then (1 : ℝ) else 0) -
    (1 / (2 * (d : ℝ))) * (if latticeInfNorm y = 1 then (1 : ℝ) else 0)

theorem standardDiscreteLaplacian_def (d : ℕ) (y : Fin d → ℤ) :
    standardDiscreteLaplacian d y =
      (if latticeInfNorm y = 0 then (1 : ℝ) else 0) -
        (1 / (2 * (d : ℝ))) * (if latticeInfNorm y = 1 then (1 : ℝ) else 0) := by rfl

@[simp]
theorem standardDiscreteLaplacian_zero (d : ℕ) :
    standardDiscreteLaplacian d 0 = 1 := by
  simp [standardDiscreteLaplacian]

theorem even_standardDiscreteLaplacian (d : ℕ) :
    Function.Even (standardDiscreteLaplacian d) := by
  intro y
  simp [standardDiscreteLaplacian]

theorem hasInteractionRange_standardDiscreteLaplacian (d : ℕ) :
    HasInteractionRange 1 (standardDiscreteLaplacian d) := by
  intro y hy
  have h0 : latticeInfNorm y ≠ 0 := by omega
  have h1 : latticeInfNorm y ≠ 1 := by omega
  simp [standardDiscreteLaplacian, h0, h1]

/-! ### Periodic box `Λ_L` of side length `2L + 1`, `Trunc_L`, and `Embed_L` -/

/-- Periodic lattice `Λ_L = (ℤ / (2L + 1)ℤ)^d` of odd side length `2L + 1`, canonically identified
with `{-L, ..., 0, ..., L}^d` via `ZMod.valMinAbs`. -/
abbrev PeriodicBox (d L : ℕ) : Type := Fin d → ZMod (2 * L + 1)

theorem card_periodicBox (d L : ℕ) :
    Fintype.card (PeriodicBox d L) = (2 * L + 1) ^ d := by
  simp [PeriodicBox, ZMod.card]

/-- Centered embedding `Λ_L ↪ ℤ^d` sending each coordinate to its minimum-absolute-value
representative in `{-L, ..., L}`. -/
def torusEmbed {d L : ℕ} (z : PeriodicBox d L) : Fin d → ℤ :=
  fun i ↦ (z i).valMinAbs

@[simp]
theorem torusEmbed_apply {d L : ℕ} (z : PeriodicBox d L) (i : Fin d) :
    torusEmbed z i = (z i).valMinAbs := by rfl

theorem torusEmbed_injective (d L : ℕ) :
    Function.Injective (torusEmbed (d := d) (L := L)) := by
  intro z w h
  ext i
  exact ZMod.injective_valMinAbs (congr_fun h i)

@[simp]
theorem torusEmbed_zero (d L : ℕ) :
    torusEmbed (0 : PeriodicBox d L) = 0 := by
  ext i
  simp [torusEmbed]

@[simp]
theorem torusEmbed_neg {d L : ℕ} (z : PeriodicBox d L) :
    torusEmbed (-z) = -torusEmbed z := by
  ext i
  change (-z i).valMinAbs = -(z i).valMinAbs
  apply ZMod.valMinAbs_neg_of_ne_half
  omega

/-- Canonical quotient projection `ℤ^d → Λ_L` modulo `2L + 1`. -/
def torusProj {d : ℕ} (L : ℕ) (x : Fin d → ℤ) : PeriodicBox d L :=
  fun i ↦ (x i : ZMod (2 * L + 1))

@[simp]
theorem torusProj_apply {d : ℕ} (L : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    torusProj L x i = (x i : ZMod (2 * L + 1)) := by rfl

@[simp]
theorem torusProj_zero (d L : ℕ) : torusProj L (0 : Fin d → ℤ) = 0 := by
  ext i; simp

@[simp]
theorem torusProj_add {d : ℕ} (L : ℕ) (x y : Fin d → ℤ) :
    torusProj L (x + y) = torusProj L x + torusProj L y := by
  ext i; simp

@[simp]
theorem torusProj_sub {d : ℕ} (L : ℕ) (x y : Fin d → ℤ) :
    torusProj L (x - y) = torusProj L x - torusProj L y := by
  ext i; simp

@[simp]
theorem torusProj_neg {d : ℕ} (L : ℕ) (x : Fin d → ℤ) :
    torusProj L (-x) = -torusProj L x := by
  ext i; simp

@[simp]
theorem torusProj_torusEmbed {d L : ℕ} (z : PeriodicBox d L) :
    torusProj L (torusEmbed z) = z := by
  ext i
  simp [torusProj, torusEmbed, ZMod.coe_valMinAbs]

theorem valMinAbs_intCast_of_natAbs_le {L : ℕ} {a : ℤ} (ha : a.natAbs ≤ L) :
    (a : ZMod (2 * L + 1)).valMinAbs = a := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  rw [Set.mem_Ioc]
  push_cast
  omega

theorem torusEmbed_torusProj_of_le {d L : ℕ} {x : Fin d → ℤ} (hx : latticeInfNorm x ≤ L) :
    torusEmbed (torusProj L x) = x := by
  ext i
  exact valMinAbs_intCast_of_natAbs_le ((latticeInfNorm_le_iff x L).mp hx i)

theorem natAbs_torusEmbed_le_self {d L : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    (torusEmbed (torusProj L x) i).natAbs ≤ (x i).natAbs := by
  dsimp [torusEmbed, torusProj]
  by_cases h : (x i).natAbs ≤ L
  · rw [valMinAbs_intCast_of_natAbs_le h]
  · exact (ZMod.natAbs_valMinAbs_le (x i : ZMod (2 * L + 1))).trans (by omega)

theorem latticeInfNorm_torusEmbed_torusProj_le {d L : ℕ} (x : Fin d → ℤ) :
    latticeInfNorm (torusEmbed (torusProj L x)) ≤ latticeInfNorm x := by
  rw [latticeInfNorm_le_iff]
  intro i
  exact (natAbs_torusEmbed_le_self x i).trans (natAbs_le_latticeInfNorm x i)

theorem japaneseBracket_torusEmbed_torusProj_le {d L : ℕ} (x : Fin d → ℤ) :
    japaneseBracket (torusEmbed (torusProj L x)) ≤ japaneseBracket x :=
  japaneseBracket_mono_coord (natAbs_torusEmbed_le_self x)

/-- Periodic `ℓ^∞` norm `|z|_L = |torusEmbed z|_∞` on `Λ_L`. -/
def torusInfNorm {d L : ℕ} (z : PeriodicBox d L) : ℕ :=
  latticeInfNorm (torusEmbed z)

theorem torusInfNorm_def {d L : ℕ} (z : PeriodicBox d L) :
    torusInfNorm z = latticeInfNorm (torusEmbed z) := by rfl

@[simp]
theorem torusInfNorm_zero (d L : ℕ) : torusInfNorm (0 : PeriodicBox d L) = 0 := by
  simp [torusInfNorm]

@[simp]
theorem torusInfNorm_neg {d L : ℕ} (z : PeriodicBox d L) :
    torusInfNorm (-z) = torusInfNorm z := by
  simp [torusInfNorm]

theorem torusInfNorm_sub_comm {d L : ℕ} (x y : PeriodicBox d L) :
    torusInfNorm (x - y) = torusInfNorm (y - x) := by
  rw [← torusInfNorm_neg (x - y), neg_sub]

theorem torusInfNorm_le (d L : ℕ) (z : PeriodicBox d L) :
    torusInfNorm z ≤ L := by
  rw [torusInfNorm, latticeInfNorm_le_iff]
  intro i
  exact (ZMod.natAbs_valMinAbs_le (z i)).trans (by omega)

theorem torusInfNorm_add_le {d L : ℕ} (z w : PeriodicBox d L) :
    torusInfNorm (z + w) ≤ torusInfNorm z + torusInfNorm w := by
  rw [torusInfNorm, latticeInfNorm_le_iff]
  intro i
  dsimp [torusEmbed]
  calc (z i + w i).valMinAbs.natAbs
      ≤ ((z i).valMinAbs + (w i).valMinAbs).natAbs := ZMod.natAbs_valMinAbs_add_le (z i) (w i)
    _ ≤ (z i).valMinAbs.natAbs + (w i).valMinAbs.natAbs := Int.natAbs_add_le _ _
    _ ≤ torusInfNorm z + torusInfNorm w :=
        Nat.add_le_add (natAbs_le_latticeInfNorm (torusEmbed z) i)
          (natAbs_le_latticeInfNorm (torusEmbed w) i)

theorem japaneseBracket_torusEmbed_le_mul {d L : ℕ} (x y : PeriodicBox d L) :
    japaneseBracket (torusEmbed y) ≤
      japaneseBracket (torusEmbed x) * (1 + Real.sqrt d * (torusInfNorm (x - y) : ℝ)) := by
  have hcoord : ∀ i : Fin d, (torusEmbed y i).natAbs ≤
      ((torusEmbed x + torusEmbed (y - x)) i).natAbs := by
    intro i
    have hsum : x i + (y i - x i) = y i := add_sub_cancel (x i) (y i)
    dsimp [torusEmbed, Pi.add_apply]
    have hle := ZMod.natAbs_valMinAbs_add_le (x i) (y i - x i)
    rwa [hsum] at hle
  calc japaneseBracket (torusEmbed y)
      ≤ japaneseBracket (torusEmbed x + torusEmbed (y - x)) := japaneseBracket_mono_coord hcoord
    _ ≤ japaneseBracket (torusEmbed x) *
          (1 + Real.sqrt d * (latticeInfNorm (torusEmbed (y - x)) : ℝ)) :=
        japaneseBracket_add_le (torusEmbed x) (torusEmbed (y - x))
    _ = japaneseBracket (torusEmbed x) * (1 + Real.sqrt d * (torusInfNorm (x - y) : ℝ)) := by
        rw [← torusInfNorm_def, torusInfNorm_sub_comm]

theorem torusEmbed_sub_eq_of_le {d L ℓ : ℕ} {x : Fin d → ℤ} {z : PeriodicBox d L}
    (hx : latticeInfNorm x + ℓ ≤ L) (hz : torusInfNorm (torusProj L x - z) ≤ ℓ) :
    torusEmbed z = x - torusEmbed (torusProj L x - z) := by
  set u := torusEmbed (torusProj L x - z)
  have hu : latticeInfNorm u ≤ ℓ := hz
  have hxu : latticeInfNorm (x - u) ≤ L := by
    calc latticeInfNorm (x - u)
        ≤ latticeInfNorm x + latticeInfNorm (-u) := latticeInfNorm_add_le x (-u)
      _ = latticeInfNorm x + latticeInfNorm u := by simp
      _ ≤ latticeInfNorm x + ℓ := Nat.add_le_add_left hu _
      _ ≤ L := hx
  have hproj : torusProj L (x - u) = z := by
    rw [torusProj_sub, torusProj_torusEmbed]
    abel
  calc torusEmbed z
      = torusEmbed (torusProj L (x - u)) := by rw [hproj]
    _ = x - u := torusEmbed_torusProj_of_le hxu

/-- Hopping potential `α_L : Λ_L → ℝ` obtained by precomposing `α : ℤ^d → ℝ` with `torusEmbed`. -/
def periodicHopping {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (z : PeriodicBox d L) : ℝ :=
  α (torusEmbed z)

@[simp]
theorem periodicHopping_apply {d : ℕ} (α : (Fin d → ℤ) → ℝ) (L : ℕ) (z : PeriodicBox d L) :
    periodicHopping α L z = α (torusEmbed z) := by rfl

theorem even_periodicHopping {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α) (L : ℕ) :
    Function.Even (periodicHopping α L) := by
  intro z
  simp [periodicHopping, hα (torusEmbed z)]

/-- Truncation `Trunc_L : (ℤ^d → ℂ) → (Λ_L → ℂ)` restricting an infinite lattice field to
`{-L, ..., L}^d`. -/
def truncPeriodic (d L : ℕ) (ψ : (Fin d → ℤ) → ℂ) : PeriodicBox d L → ℂ :=
  fun z ↦ ψ (torusEmbed z)

theorem truncPeriodic_def (d L : ℕ) (ψ : (Fin d → ℤ) → ℂ) :
    truncPeriodic d L ψ = fun z ↦ ψ (torusEmbed z) := by rfl

@[simp]
theorem truncPeriodic_apply (d L : ℕ) (ψ : (Fin d → ℤ) → ℂ) (z : PeriodicBox d L) :
    truncPeriodic d L ψ z = ψ (torusEmbed z) := by rfl

/-- Periodic extension `Embed_L : (Λ_L → ℂ) → (ℤ^d → ℂ)` lifting a field on `Λ_L` to a
`(2L + 1)`-periodic field on `ℤ^d`. -/
def embedPeriodic (d L : ℕ) (ψL : PeriodicBox d L → ℂ) : (Fin d → ℤ) → ℂ :=
  fun x ↦ ψL (torusProj L x)

theorem embedPeriodic_def (d L : ℕ) (ψL : PeriodicBox d L → ℂ) :
    embedPeriodic d L ψL = fun x ↦ ψL (torusProj L x) := by rfl

@[simp]
theorem embedPeriodic_apply (d L : ℕ) (ψL : PeriodicBox d L → ℂ) (x : Fin d → ℤ) :
    embedPeriodic d L ψL x = ψL (torusProj L x) := by rfl

theorem embedPeriodic_injective (d L : ℕ) :
    Function.Injective (embedPeriodic d L) := by
  intro ψ₁ ψ₂ h
  ext z
  simpa using congr_fun h (torusEmbed z)

@[simp]
theorem truncPeriodic_comp_embedPeriodic (d L : ℕ) (ψL : PeriodicBox d L → ℂ) :
    truncPeriodic d L (embedPeriodic d L ψL) = ψL := by
  ext z
  simp

theorem embedPeriodic_periodic (d L : ℕ) (ψL : PeriodicBox d L → ℂ)
    (x n : Fin d → ℤ) :
    embedPeriodic d L ψL (x + ((2 * L + 1 : ℤ) • n)) = embedPeriodic d L ψL x := by
  simp only [embedPeriodic_apply]
  congr 1
  ext i
  have hcast : ((2 * L + 1 : ℤ) : ZMod (2 * L + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * L + 1)
  simp [torusProj, Pi.add_apply, hcast]

theorem embedPeriodic_truncPeriodic_of_le {d L : ℕ} (ψ : (Fin d → ℤ) → ℂ)
    {x : Fin d → ℤ} (hx : latticeInfNorm x ≤ L) :
    embedPeriodic d L (truncPeriodic d L ψ) x = ψ x := by
  simp [torusEmbed_torusProj_of_le hx]

theorem tendsto_embedPeriodic_truncPeriodic {d : ℕ} (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    Tendsto (fun L ↦ embedPeriodic d L (truncPeriodic d L ψ) x) atTop (𝓝 (ψ x)) :=
  tendsto_const_nhds.congr' <|
    (eventually_ge_atTop (latticeInfNorm x)).mono fun _ hL ↦
      (embedPeriodic_truncPeriodic_of_le ψ hL).symm

/-! ### DNLS evolution polynomials, Cauchy problems, and conserved quantities -/

/-- Local cubic evolution operator `G_x(ψ) = ∑_{y ∈ ℤ^d} α(x - y) ψ(y) + λ |ψ(x)|^2 ψ(x)` of the
infinite DNLS at site `x ∈ ℤ^d`. -/
noncomputable def dnlsRHS {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : ℂ :=
  (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ψ y) + (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x

theorem dnlsRHS_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    dnlsRHS α lam ψ x =
      (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ψ y) + (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x := by rfl

theorem summable_hopping_mul {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : HasInteractionRange ℓ α)
    (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    Summable fun y : Fin d → ℤ ↦ (α (x - y) : ℂ) * ψ y := by
  refine summable_of_ne_finset_zero (s := latticeBall d x ℓ) fun y hy ↦ ?_
  rw [mem_latticeBall_iff, not_le] at hy
  simp [hα (x - y) hy]

theorem dnlsRHS_eq_sum {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : HasInteractionRange ℓ α)
    (lam : ℝ) (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    dnlsRHS α lam ψ x =
      (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ y) +
        (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x := by
  rw [dnlsRHS, tsum_eq_sum]
  intro y hy
  rw [mem_latticeBall_iff, not_le] at hy
  simp [hα (x - y) hy]

/-- Local quintic polynomial `P^x(ψ)` giving `d²/dt² ψ_t(x) = P^x(ψ_t)` along DNLS trajectories. -/
noncomputable def dnlsSecondOrder {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) : ℂ :=
  -(∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ∑' z : Fin d → ℤ, (α (y - z) : ℂ) * ψ z)
  - (lam : ℂ) * (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y)
  - 2 * (lam : ℂ) * (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ))
  - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ x‖ ^ 4 : ℝ) * ψ x
  + (lam : ℂ) * ψ x ^ 2 * (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * conj (ψ y))

theorem dnlsSecondOrder_eq_sum {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : HasInteractionRange ℓ α)
    (lam : ℝ) (ψ : (Fin d → ℤ) → ℂ) (x : Fin d → ℤ) :
    dnlsSecondOrder α lam ψ x =
      -(∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
          ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ z)
      - (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y)
      - 2 * (lam : ℂ) * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ))
      - ((lam ^ 2 : ℝ) : ℂ) * (‖ψ x‖ ^ 4 : ℝ) * ψ x
      + (lam : ℂ) * ψ x ^ 2 * (∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ y)) := by
  dsimp [dnlsSecondOrder]
  have h1 : (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ∑' z : Fin d → ℤ, (α (y - z) : ℂ) * ψ z) =
      ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) *
        ∑ z ∈ latticeBall d y ℓ, (α (y - z) : ℂ) * ψ z := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun y _ ↦ congr_arg _ ?_
      rw [tsum_eq_sum]
      intro z hz
      rw [mem_latticeBall_iff, not_le] at hz
      simp [hα (y - z) hz]
    · intro y hy
      rw [mem_latticeBall_iff, not_le] at hy
      simp [hα (x - y) hy]
  have h2 : (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y) =
      ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (‖ψ y‖ ^ 2 : ℝ) * ψ y := by
    rw [tsum_eq_sum]; intro y hy; rw [mem_latticeBall_iff, not_le] at hy; simp [hα (x - y) hy]
  have h3 : (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ)) =
      ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * ψ y * (‖ψ x‖ ^ 2 : ℝ) := by
    rw [tsum_eq_sum]; intro y hy; rw [mem_latticeBall_iff, not_le] at hy; simp [hα (x - y) hy]
  have h4 : (∑' y : Fin d → ℤ, (α (x - y) : ℂ) * conj (ψ y)) =
      ∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * conj (ψ y) := by
    rw [tsum_eq_sum]; intro y hy; rw [mem_latticeBall_iff, not_le] at hy; simp [hα (x - y) hy]
  rw [h1, h2, h3, h4]

/-- Pointwise `C^1` solution on `[0, ∞)` to the infinite DNLS Cauchy problem
`i d/dt ψ_t(x) = ∑_{y ∈ ℤ^d} α(x - y) ψ_t(y) + λ |ψ_t(x)|^2 ψ_t(x)` with initial value `ψ₀`. -/
def IsSolution {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (ψ : ℝ → (Fin d → ℤ) → ℂ) : Prop :=
  (∀ x : Fin d → ℤ, ψ 0 x = ψ₀ x) ∧
  (∀ x : Fin d → ℤ, ContDiffOn ℝ 1 (fun t ↦ ψ t x) (Ici 0)) ∧
  ∀ x : Fin d → ℤ, ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun s ↦ ψ s x) (-I * dnlsRHS α lam (ψ t) x) (Ici 0) t

@[simp]
theorem isSolution_iff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (ψ : ℝ → (Fin d → ℤ) → ℂ) :
    IsSolution α lam ψ₀ ψ ↔
      (∀ x : Fin d → ℤ, ψ 0 x = ψ₀ x) ∧
      (∀ x : Fin d → ℤ, ContDiffOn ℝ 1 (fun t ↦ ψ t x) (Ici 0)) ∧
      ∀ x : Fin d → ℤ, ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ ψ s x) (-I * dnlsRHS α lam (ψ t) x) (Ici 0) t := by rfl

/-- Local cubic evolution operator `G_x(ψ)` of the `(2L + 1)`-periodic finite DNLS on `Λ_L`. -/
noncomputable def finiteDnlsRHS {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) : ℂ :=
  (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y) +
    (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x

theorem finiteDnlsRHS_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) :
    finiteDnlsRHS α lam L ψ x =
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y) +
        (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x := by rfl

@[simp]
theorem finiteDnlsRHS_apply {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) (x : PeriodicBox d L) :
    finiteDnlsRHS α lam L ψ x =
      (∑ y : PeriodicBox d L, (periodicHopping α L (x - y) : ℂ) * ψ y) +
        (lam : ℂ) * (‖ψ x‖ ^ 2 : ℝ) * ψ x := by rfl

theorem finiteDnlsRHS_eq_dnlsRHS_embedPeriodic {d L ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα : HasInteractionRange ℓ α) (lam : ℝ) (ψ : PeriodicBox d L → ℂ)
    {x : Fin d → ℤ} (hx : latticeInfNorm x + ℓ ≤ L) :
    finiteDnlsRHS α lam L ψ (torusProj L x) =
      dnlsRHS α lam (embedPeriodic d L ψ) x := by
  rw [finiteDnlsRHS_apply, dnlsRHS_eq_sum hα]
  congr 1
  symm
  refine Finset.sum_bij_ne_zero (fun y _ _ ↦ torusProj L y) ?_ ?_ ?_ ?_
  · intro y _ _
    exact Finset.mem_univ _
  · intro y₁ hy₁ _ y₂ hy₂ _ hproj
    rw [mem_latticeBall_iff] at hy₁ hy₂
    have hy1L : latticeInfNorm y₁ ≤ L := by
      have h := latticeInfNorm_add_le x (y₁ - x)
      rw [show x + (y₁ - x) = y₁ by abel, latticeInfNorm_sub_comm] at h
      exact h.trans ((Nat.add_le_add_left hy₁ _).trans hx)
    have hy2L : latticeInfNorm y₂ ≤ L := by
      have h := latticeInfNorm_add_le x (y₂ - x)
      rw [show x + (y₂ - x) = y₂ by abel, latticeInfNorm_sub_comm] at h
      exact h.trans ((Nat.add_le_add_left hy₂ _).trans hx)
    rw [← torusEmbed_torusProj_of_le hy1L, ← torusEmbed_torusProj_of_le hy2L, hproj]
  · intro z _ hne
    have hz : torusInfNorm (torusProj L x - z) ≤ ℓ := by
      by_contra hgt
      apply hne
      have hzero := hα (torusEmbed (torusProj L x - z)) (Nat.lt_of_not_ge hgt)
      simp [periodicHopping, hzero]
    let y := torusEmbed z
    have hy_ball : y ∈ latticeBall d x ℓ := by
      rw [mem_latticeBall_iff]
      have heq := torusEmbed_sub_eq_of_le hx hz
      have hsub : x - y = torusEmbed (torusProj L x - z) := by
        dsimp [y]; rw [heq]; abel
      rw [hsub]
      exact hz
    have hcoeff : torusEmbed (torusProj L x - z) = x - y := by
      have heq := torusEmbed_sub_eq_of_le hx hz
      dsimp [y]; rw [heq]; abel
    refine ⟨y, hy_ball, ?_, torusProj_torusEmbed z⟩
    simpa [periodicHopping, y, hcoeff] using hne
  · intro y hy _
    rw [mem_latticeBall_iff] at hy
    have hxyL : latticeInfNorm (x - y) ≤ L := hy.trans ((Nat.le_add_left ℓ _).trans hx)
    rw [← torusProj_sub, periodicHopping_apply, torusEmbed_torusProj_of_le hxyL,
      embedPeriodic_apply]

/-- Solution on `[0, ∞)` to the `(2L + 1)`-periodic finite DNLS Cauchy problem on `Λ_L`. -/
def IsFiniteSolution {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ₀ : PeriodicBox d L → ℂ) (ψ : ℝ → PeriodicBox d L → ℂ) : Prop :=
  ψ 0 = ψ₀ ∧
  ContDiffOn ℝ 1 ψ (Ici 0) ∧
  ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
    HasDerivWithinAt (fun s ↦ ψ s x) (-I * finiteDnlsRHS α lam L (ψ t) x) (Ici 0) t

@[simp]
theorem isFiniteSolution_iff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ₀ : PeriodicBox d L → ℂ) (ψ : ℝ → PeriodicBox d L → ℂ) :
    IsFiniteSolution α lam L ψ₀ ψ ↔
      ψ 0 = ψ₀ ∧
      ContDiffOn ℝ 1 ψ (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ), ∀ x : PeriodicBox d L,
        HasDerivWithinAt (fun s ↦ ψ s x) (-I * finiteDnlsRHS α lam L (ψ t) x) (Ici 0) t := by rfl

/-- Total particle number (`ℓ^2(Λ_L)` norm squared) `N_L(ψ) = ∑_{x ∈ Λ_L} |ψ(x)|^2`. -/
noncomputable def finiteParticleNumber {d L : ℕ} (ψ : PeriodicBox d L → ℂ) : ℝ :=
  ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 2

theorem finiteParticleNumber_def {d L : ℕ} (ψ : PeriodicBox d L → ℂ) :
    finiteParticleNumber ψ = ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 2 := by rfl

@[simp]
theorem finiteParticleNumber_apply {d L : ℕ} (ψ : PeriodicBox d L → ℂ) :
    finiteParticleNumber ψ = ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 2 := by rfl

theorem finiteParticleNumber_nonneg {d L : ℕ} (ψ : PeriodicBox d L → ℂ) :
    0 ≤ finiteParticleNumber ψ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Real-valued Hamiltonian energy
`H_L(ψ) = ∑_{x, y ∈ Λ_L} α_L(x - y) Re(ψ(x) conj(ψ(y))) + (λ / 2) ∑_{x ∈ Λ_L} |ψ(x)|^4`
of the finite periodic DNLS (the imaginary part of the symmetric quadratic form vanishes). -/
noncomputable def finiteHamiltonian {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) : ℝ :=
  (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
    periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re) +
  (lam / 2) * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4

theorem finiteHamiltonian_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (L : ℕ)
    (ψ : PeriodicBox d L → ℂ) :
    finiteHamiltonian α lam L ψ =
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        periodicHopping α L (x - y) * (ψ x * conj (ψ y)).re) +
      (lam / 2) * ∑ x : PeriodicBox d L, ‖ψ x‖ ^ 4 := by rfl

/-- Complex-valued expression for `H_L(ψ)` matching the display equation in Section 2 when `α` is
even (`Im = 0`). -/
theorem coe_finiteHamiltonian_eq {d : ℕ} {α : (Fin d → ℤ) → ℝ} (hα : Function.Even α)
    (lam : ℝ) (L : ℕ) (ψ : PeriodicBox d L → ℂ) :
    (finiteHamiltonian α lam L ψ : ℂ) =
      (∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
        (periodicHopping α L (x - y) : ℂ) * ψ x * conj (ψ y)) +
      ((lam / 2 : ℝ) : ℂ) * ∑ x : PeriodicBox d L, (‖ψ x‖ ^ 4 : ℝ) := by
  have heven := even_periodicHopping hα L
  let Q : ℂ := ∑ x : PeriodicBox d L, ∑ y : PeriodicBox d L,
    (periodicHopping α L (x - y) : ℂ) * ψ x * conj (ψ y)
  have him : Q.im = 0 := by
    have hswap : Q = conj Q := by
      dsimp [Q]
      rw [map_sum]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hsym : periodicHopping α L (y - x) = periodicHopping α L (x - y) := by
        rw [← heven (x - y), neg_sub]
      rw [map_mul, map_mul, conj_ofReal, conj_conj, hsym]
      ring
    have := congr_arg Complex.im hswap
    simp only [conj_im] at this
    linarith
  apply Complex.ext
  · simp [finiteHamiltonian, mul_assoc]
  · rw [Complex.ofReal_im, Complex.add_im, him, zero_add]
    simp [-Complex.ofReal_pow]

/-! ### Weighted sequence spaces `X_Φ`, `U_q`, and `X_p` -/

/-- The weighted `ℓ^∞` sequence space `X_Φ = {ψ : ℤ^d → ℂ | sup_{x ∈ ℤ^d} |ψ(x)| Φ(x) < ∞}`. -/
def weightedSpace {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) : Set ((Fin d → ℤ) → ℂ) :=
  {ψ | BddAbove (range fun x ↦ ‖ψ x‖ * Φ x)}

@[simp]
theorem mem_weightedSpace_iff {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    ψ ∈ weightedSpace Φ ↔ BddAbove (range fun x ↦ ‖ψ x‖ * Φ x) := by rfl

/-- Weighted supremum norm `‖ψ‖_Φ = sup_{x ∈ ℤ^d} |ψ(x)| Φ(x)`. -/
noncomputable def weightedNorm {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) (ψ : (Fin d → ℤ) → ℂ) : ℝ :=
  ⨆ x : Fin d → ℤ, ‖ψ x‖ * Φ x

theorem weightedNorm_def {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    weightedNorm Φ ψ = ⨆ x : Fin d → ℤ, ‖ψ x‖ * Φ x := by rfl

theorem mul_weight_le_weightedNorm {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} {ψ : (Fin d → ℤ) → ℂ}
    (hψ : ψ ∈ weightedSpace Φ) (x : Fin d → ℤ) :
    ‖ψ x‖ * Φ x ≤ weightedNorm Φ ψ :=
  le_ciSup hψ x

theorem weightedNorm_nonneg {d : ℕ} {Φ : (Fin d → ℤ) → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    {ψ : (Fin d → ℤ) → ℂ} (hψ : ψ ∈ weightedSpace Φ) :
    0 ≤ weightedNorm Φ ψ :=
  (mul_nonneg (norm_nonneg (ψ 0)) (hΦ 0)).trans (mul_weight_le_weightedNorm hψ 0)

theorem mem_weightedSpace_and_weightedNorm_le_iff {d : ℕ} {Φ : (Fin d → ℤ) → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) (ψ : (Fin d → ℤ) → ℂ) (M : ℝ) :
    (ψ ∈ weightedSpace Φ ∧ weightedNorm Φ ψ ≤ M) ↔
      0 ≤ M ∧ ∀ x : Fin d → ℤ, ‖ψ x‖ * Φ x ≤ M := by
  constructor
  · rintro ⟨hψ, hM⟩
    exact ⟨(weightedNorm_nonneg hΦ hψ).trans hM,
      fun x ↦ (mul_weight_le_weightedNorm hψ x).trans hM⟩
  · rintro ⟨_, hbound⟩
    have hbdd : BddAbove (range fun x ↦ ‖ψ x‖ * Φ x) := ⟨M, forall_mem_range.mpr hbound⟩
    exact ⟨hbdd, ciSup_le hbound⟩

theorem zero_mem_weightedSpace {d : ℕ} (Φ : (Fin d → ℤ) → ℝ) :
    (0 : (Fin d → ℤ) → ℂ) ∈ weightedSpace Φ := by
  simp

/-- Exponential weight `Φ(x) = e^{-q |x|_∞}` on `ℤ^d`. -/
noncomputable def expWeight (d : ℕ) (q : ℝ) (x : Fin d → ℤ) : ℝ :=
  Real.exp (-q * (latticeInfNorm x : ℝ))

@[simp]
theorem expWeight_apply (d : ℕ) (q : ℝ) (x : Fin d → ℤ) :
    expWeight d q x = Real.exp (-q * (latticeInfNorm x : ℝ)) := by rfl

theorem expWeight_pos (d : ℕ) (q : ℝ) (x : Fin d → ℤ) : 0 < expWeight d q x :=
  Real.exp_pos _

/-- Space `U_q` of `q`-exponentially bounded sequences on `ℤ^d`. -/
noncomputable def expSpace (d : ℕ) (q : ℝ) : Set ((Fin d → ℤ) → ℂ) :=
  weightedSpace (expWeight d q)

/-- Norm `‖ψ‖_{U_q} = sup_{x ∈ ℤ^d} e^{-q |x|_∞} |ψ(x)|` on `U_q`. -/
noncomputable def expNorm (d : ℕ) (q : ℝ) (ψ : (Fin d → ℤ) → ℂ) : ℝ :=
  weightedNorm (expWeight d q) ψ

@[simp]
theorem mem_expSpace_iff (d : ℕ) (q : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    ψ ∈ expSpace d q ↔ BddAbove (range fun x ↦ ‖ψ x‖ * expWeight d q x) := by rfl

theorem expNorm_def (d : ℕ) (q : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    expNorm d q ψ = weightedNorm (expWeight d q) ψ := by rfl

/-- Power-law weight `Φ(x) = ⟨x⟩^{-p}` on `ℤ^d`. -/
noncomputable def powerLawWeight (d : ℕ) (p : ℝ) (x : Fin d → ℤ) : ℝ :=
  japaneseBracket x ^ (-p)

@[simp]
theorem powerLawWeight_apply (d : ℕ) (p : ℝ) (x : Fin d → ℤ) :
    powerLawWeight d p x = japaneseBracket x ^ (-p) := by rfl

theorem powerLawWeight_pos (d : ℕ) (p : ℝ) (x : Fin d → ℤ) : 0 < powerLawWeight d p x :=
  Real.rpow_pos_of_pos (japaneseBracket_pos x) (-p)

/-- Space `X_p` of `p`-power-law bounded sequences on `ℤ^d`. -/
noncomputable def powerLawSpace (d : ℕ) (p : ℝ) : Set ((Fin d → ℤ) → ℂ) :=
  weightedSpace (powerLawWeight d p)

/-- Norm `‖ψ‖_p = sup_{x ∈ ℤ^d} ⟨x⟩^{-p} |ψ(x)|` on `X_p`. -/
noncomputable def powerLawNorm (d : ℕ) (p : ℝ) (ψ : (Fin d → ℤ) → ℂ) : ℝ :=
  weightedNorm (powerLawWeight d p) ψ

@[simp]
theorem mem_powerLawSpace_iff (d : ℕ) (p : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    ψ ∈ powerLawSpace d p ↔ BddAbove (range fun x ↦ ‖ψ x‖ * powerLawWeight d p x) := by rfl

theorem powerLawNorm_def (d : ℕ) (p : ℝ) (ψ : (Fin d → ℤ) → ℂ) :
    powerLawNorm d p ψ = weightedNorm (powerLawWeight d p) ψ := by rfl

/-- Monotonicity of power-law sequence spaces: `X_p ⊆ X_{p'}` for `p ≤ p'`. -/
theorem powerLawSpace_mono {d : ℕ} {p p' : ℝ} (hpp' : p ≤ p') :
    powerLawSpace d p ⊆ powerLawSpace d p' := by
  rintro ψ ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle : japaneseBracket x ^ (-p') ≤ japaneseBracket x ^ (-p) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (neg_le_neg hpp')
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg (ψ x))).trans (hM ⟨x, rfl⟩)

/-- Monotonicity of exponentially bounded sequence spaces: `U_q ⊆ U_{q'}` for `q ≤ q'`. -/
theorem expSpace_mono {d : ℕ} {q q' : ℝ} (hqq' : q ≤ q') :
    expSpace d q ⊆ expSpace d q' := by
  rintro ψ ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle : expWeight d q' x ≤ expWeight d q x := by
    apply Real.exp_le_exp.mpr
    have hx : 0 ≤ (latticeInfNorm x : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact (mul_le_mul_of_nonneg_left hle (norm_nonneg (ψ x))).trans (hM ⟨x, rfl⟩)

/-- Every power-law bounded space `X_p` is contained in every exponentially bounded space `U_q`
for `q > 0`. -/
theorem powerLawSpace_subset_expSpace {d : ℕ} (p : ℝ) {q : ℝ} (hq : 0 < q) :
    powerLawSpace d p ⊆ expSpace d q := by
  rintro ψ ⟨M, hM⟩
  have hM0 : 0 ≤ M :=
    (mul_nonneg (norm_nonneg (ψ 0)) (powerLawWeight_pos d p 0).le).trans (hM ⟨0, rfl⟩)
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge (max p 0)
  have hpm : p ≤ (m : ℝ) := (le_max_left p 0).trans hm
  let δ : ℝ := q / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let C : ℝ := (1 + Real.sqrt d / δ) ^ m
  refine ⟨M * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hψx : ‖ψ x‖ ≤ M * japaneseBracket x ^ p := by
    have h := hM ⟨x, rfl⟩
    dsimp [powerLawWeight] at h
    rw [Real.rpow_neg (japaneseBracket_pos x).le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos (japaneseBracket_pos x) p)] at h
    exact h
  have hjb : japaneseBracket x ≤ 1 + Real.sqrt d * (latticeInfNorm x : ℝ) := by
    simpa using japaneseBracket_add_le (0 : Fin d → ℤ) x
  set v : ℝ := (latticeInfNorm x : ℝ)
  have hv : 0 ≤ v := Nat.cast_nonneg _
  have hpow : japaneseBracket x ^ p ≤ (1 + Real.sqrt d * v) ^ m := by
    calc japaneseBracket x ^ p
        ≤ japaneseBracket x ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) hpm
      _ ≤ (1 + Real.sqrt d * v) ^ (m : ℝ) :=
          Real.rpow_le_rpow (japaneseBracket_pos x).le hjb (Nat.cast_nonneg m)
      _ = (1 + Real.sqrt d * v) ^ m := Real.rpow_natCast _ m
  have hlin : 1 + Real.sqrt d * v ≤ (1 + Real.sqrt d / δ) * Real.exp (δ * v) := by
    have h1 : 1 + Real.sqrt d * v ≤ (1 + Real.sqrt d / δ) * (1 + δ * v) := by
      have hdiv : (Real.sqrt d / δ) * (δ * v) = Real.sqrt d * v := by field_simp [hδ.ne']
      have hnn : 0 ≤ Real.sqrt d / δ := by positivity
      have hdv : 0 ≤ δ * v := by positivity
      nlinarith
    have h2 : 1 + δ * v ≤ Real.exp (δ * v) := by linarith [Real.add_one_le_exp (δ * v)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hexp_le : (1 + Real.sqrt d * v) ^ m * Real.exp (-q * v) ≤ C := by
    calc (1 + Real.sqrt d * v) ^ m * Real.exp (-q * v)
        ≤ ((1 + Real.sqrt d / δ) * Real.exp (δ * v)) ^ m * Real.exp (-q * v) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin m) (Real.exp_pos _).le
      _ = C * Real.exp (((m : ℝ) * δ - q) * v) := by
          dsimp [C]
          rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
      _ ≤ C * 1 := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
          have hle : (m : ℝ) * δ ≤ q := by
            dsimp [δ]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            linarith
          nlinarith
      _ = C := mul_one C
  calc ‖ψ x‖ * expWeight d q x
      ≤ (M * japaneseBracket x ^ p) * Real.exp (-q * v) :=
        mul_le_mul_of_nonneg_right hψx (Real.exp_pos _).le
    _ ≤ (M * (1 + Real.sqrt d * v) ^ m) * Real.exp (-q * v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM0) (Real.exp_pos _).le
    _ = M * ((1 + Real.sqrt d * v) ^ m * Real.exp (-q * v)) := by ring
    _ ≤ M * C := mul_le_mul_of_nonneg_left hexp_le hM0

theorem embedPeriodic_truncPeriodic_mem_expSpace {d : ℕ} (L : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {ψ : (Fin d → ℤ) → ℂ} (hψ : ψ ∈ expSpace d q) :
    embedPeriodic d L (truncPeriodic d L ψ) ∈ expSpace d q ∧
      expNorm d q (embedPeriodic d L (truncPeriodic d L ψ)) ≤ expNorm d q ψ := by
  rw [expSpace, expNorm_def, mem_weightedSpace_and_weightedNorm_le_iff
    (fun x ↦ (expWeight_pos d q x).le)]
  refine ⟨weightedNorm_nonneg (fun x ↦ (expWeight_pos d q x).le) hψ, fun x ↦ ?_⟩
  set x' := torusEmbed (torusProj L x)
  have hx' : latticeInfNorm x' ≤ latticeInfNorm x := latticeInfNorm_torusEmbed_torusProj_le x
  have hw : expWeight d q x ≤ expWeight d q x' := by
    apply Real.exp_le_exp.mpr
    have hcast : (latticeInfNorm x' : ℝ) ≤ (latticeInfNorm x : ℝ) := by exact_mod_cast hx'
    nlinarith
  calc ‖embedPeriodic d L (truncPeriodic d L ψ) x‖ * expWeight d q x
      = ‖ψ x'‖ * expWeight d q x := by simp [x']
    _ ≤ ‖ψ x'‖ * expWeight d q x' := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ expNorm d q ψ := mul_weight_le_weightedNorm hψ x'

theorem embedPeriodic_truncPeriodic_mem_powerLawSpace {d : ℕ} (L : ℕ) {p : ℝ} (hp : 0 ≤ p)
    {ψ : (Fin d → ℤ) → ℂ} (hψ : ψ ∈ powerLawSpace d p) :
    embedPeriodic d L (truncPeriodic d L ψ) ∈ powerLawSpace d p ∧
      powerLawNorm d p (embedPeriodic d L (truncPeriodic d L ψ)) ≤ powerLawNorm d p ψ := by
  rw [powerLawSpace, powerLawNorm_def, mem_weightedSpace_and_weightedNorm_le_iff
    (fun x ↦ (powerLawWeight_pos d p x).le)]
  refine ⟨weightedNorm_nonneg (fun x ↦ (powerLawWeight_pos d p x).le) hψ, fun x ↦ ?_⟩
  set x' := torusEmbed (torusProj L x)
  have hx' : japaneseBracket x' ≤ japaneseBracket x := japaneseBracket_torusEmbed_torusProj_le x
  have hw : powerLawWeight d p x ≤ powerLawWeight d p x' :=
    Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos x') hx' (by linarith)
  calc ‖embedPeriodic d L (truncPeriodic d L ψ) x‖ * powerLawWeight d p x
      = ‖ψ x'‖ * powerLawWeight d p x := by simp [x']
    _ ≤ ‖ψ x'‖ * powerLawWeight d p x' := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ powerLawNorm d p ψ := mul_weight_le_weightedNorm hψ x'

/-- Strictness of the inclusion `X_{1/2} ⊂ ⋂_{q > 0} U_q` on `ℤ^d` (`d ≥ 1`), witnessed by
`ψ(x) = ⟨x⟩`. -/
theorem powerLawSpace_half_ssubset_iInter_expSpace {d : ℕ} [NeZero d] :
    powerLawSpace d (1 / 2) ⊂ ⋂ (q : ℝ) (_ : 0 < q), expSpace d q := by
  refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro ψ hψ
    simp only [mem_iInter]
    intro q hq
    exact powerLawSpace_subset_expSpace (1 / 2) hq hψ
  · intro heq
    let ψ : (Fin d → ℤ) → ℂ := fun x ↦ (japaneseBracket x : ℂ)
    have hψ_one : ψ ∈ powerLawSpace d 1 := by
      use 1
      rintro _ ⟨x, rfl⟩
      have hpos := japaneseBracket_pos x
      simp [ψ, powerLawWeight, abs_of_pos hpos, Real.rpow_neg_one, mul_inv_cancel₀ hpos.ne']
    have hψ_inter : ψ ∈ ⋂ (q : ℝ) (_ : 0 < q), expSpace d q := by
      simp only [mem_iInter]
      intro q hq
      exact powerLawSpace_subset_expSpace 1 hq hψ_one
    rw [← heq] at hψ_inter
    rcases hψ_inter with ⟨M, hM⟩
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max M 0 ^ 2)
    let x : Fin d → ℤ := fun _ ↦ (n + 1 : ℤ)
    have hbound : ‖ψ x‖ * powerLawWeight d (1 / 2) x ≤ M := hM ⟨x, rfl⟩
    have hpos := japaneseBracket_pos x
    have hnorm : ‖ψ x‖ * powerLawWeight d (1 / 2) x = Real.sqrt (japaneseBracket x) := by
      have h1 : ‖ψ x‖ = japaneseBracket x := by simp [ψ, abs_of_pos hpos]
      rw [h1, powerLawWeight_apply, ← Real.rpow_one_add' hpos.le (by norm_num)]
      norm_num [Real.sqrt_eq_rpow]
    rw [hnorm] at hbound
    have hx_gt : (n + 1 : ℝ) ≤ japaneseBracket x := by
      rw [japaneseBracket]
      have h0 : Fin d := ⟨0, NeZero.pos d⟩
      have hle : ((x h0 : ℝ) ^ 2) ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h0)
      have hxh0 : (x h0 : ℝ) = (n : ℝ) + 1 := by simp [x]
      have h1 : ((n + 1 : ℝ)) ^ 2 ≤ 1 + ∑ i : Fin d, (x i : ℝ) ^ 2 := by
        rw [hxh0] at hle
        linarith
      calc (n + 1 : ℝ)
          = Real.sqrt (((n + 1 : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 + ∑ i : Fin d, (x i : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    have hM_lt : M < Real.sqrt (japaneseBracket x) := by
      calc M ≤ max M 0 := le_max_left M 0
        _ = Real.sqrt (max M 0 ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hn
        _ ≤ Real.sqrt (japaneseBracket x) := Real.sqrt_le_sqrt (by linarith)
    linarith

end Papers.arxiv_2303_06325
