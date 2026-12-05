module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import PaperLib.Analysis.SeipSamplingInterpolation.PerturbedLatticeSigma
public import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma

import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Symmetric Weierstrass Product for Scaled Square Lattices

This module constructs the scaled square lattice `Λ_β = √(π / β) (ℤ + i ℤ)` and proves locally
uniform convergence on `ℂ` of its symmetric four-fold Weierstrass canonical product to the
normalized square-lattice Weierstrass sigma function `σ_a(z) / σ_a'(0)`, together with reusable
logarithmic-Cauchy and shell-summation helpers for perturbed Weierstrass products in Philipp Grohs,
Lukas Liehr, and Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville
sets"* (`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), under standard Lean axioms.

## Main declarations

- Scaled square lattice: `squareLatticeSeq`, `squareLatticeSet`, `squareLatticeSeq_injective`,
  `squareLatticePoint_ne_zero`, `sum_latticeBox_erase_inv_pow`.
- Symmetric Weierstrass product and convergence helpers: `weierstrassSquareProdN`,
  `weierstrassSquareProdN_eq_latticeBox`, `weierstrassSquareProdN_eq_mul_latticeBox`,
  `norm_log_one_sub_le`, `norm_exp_sub_exp_le`, `tendstoUniformlyOn_ball_of_log_cauchy`,
  `sum_shell_inv_pow_le`, `inv_pow_le_inv_sub`, `dense_compl_of_isUniformlyDiscrete`,
  `deriv_squareLatticeSigma_zero_ne_zero`, `tendstoLocallyUniformly_weierstrassSquareProdN`,
  `tendstoUniformlyOn_weierstrassSquareProdN`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 4.1 (`main.tex:487-495`): `squareLatticeSeq`, `squareLatticeSet`,
  `weierstrassSquareProdN`, `tendstoLocallyUniformly_weierstrassSquareProdN`.

## Formalization notes

None.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Square Lattice `Λ_β` and Symmetric Weierstrass Product -/

/-- Scaled square-lattice enumeration `λ_{mn} = √(π / β) (m + i n)` indexed by `ℤ × ℤ`. -/
def squareLatticeSeq (β : ℝ) (p : ℤ × ℤ) : ℂ :=
  Complex.squareLatticePoint (Real.sqrt (Real.pi / β)) p

/-- Definitional equation for `squareLatticeSeq`. -/
theorem squareLatticeSeq_def (β : ℝ) (p : ℤ × ℤ) :
    squareLatticeSeq β p = Complex.squareLatticePoint (Real.sqrt (Real.pi / β)) p := by rfl

/-- Evaluation of `squareLatticeSeq`. -/
@[simp, grind =]
theorem squareLatticeSeq_apply (β : ℝ) (p : ℤ × ℤ) :
    squareLatticeSeq β p =
      ((Real.sqrt (Real.pi / β) : ℝ) : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
  rw [squareLatticeSeq_def, Complex.squareLatticePoint_apply]

/-- The square lattice `Λ_β = √(π / β) (ℤ + i ℤ)` as a subset of `ℂ`. -/
def squareLatticeSet (β : ℝ) : Set ℂ := Set.range (squareLatticeSeq β)

/-- Definitional equation for `squareLatticeSet`. -/
theorem squareLatticeSet_def (β : ℝ) : squareLatticeSet β = Set.range (squareLatticeSeq β) := by rfl

/-- Membership characterization for `squareLatticeSet`. -/
@[simp, grind =]
theorem mem_squareLatticeSet_iff {β : ℝ} {z : ℂ} :
    z ∈ squareLatticeSet β ↔ ∃ p : ℤ × ℤ, squareLatticeSeq β p = z := by rfl

/-- For `β > 0`, `squareLatticeSeq β` is injective. -/
theorem squareLatticeSeq_injective {β : ℝ} (hβ : 0 < β) : Function.Injective (squareLatticeSeq β) :=
  Complex.squareLatticePoint_injective (Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ))

private def squareQuad (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 0 (N : ℤ)

private def rotQuad (p : ℤ × ℤ) : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => p | ⟨1, _⟩ => (-p.2, p.1) | ⟨2, _⟩ => (-p.1, -p.2) | ⟨3, _⟩ => (p.2, -p.1)

private lemma squareLatticePoint_rotQuad (a : ℝ) (p : ℤ × ℤ) (k : Fin 4) :
    Complex.squareLatticePoint a (rotQuad p k) =
      Complex.I ^ (k : ℕ) * Complex.squareLatticePoint a p := by
  fin_cases k <;> simp [rotQuad, Complex.squareLatticePoint_apply, Complex.I_sq,
    Complex.I_pow_three] <;> ring_nf <;> simp [Complex.I_sq]

private lemma rotQuad_injOn_squareQuad (N : ℕ) :
    Set.InjOn (fun x : (ℤ × ℤ) × Fin 4 ↦ rotQuad x.1 x.2)
      ((squareQuad N ×ˢ (Finset.univ : Finset (Fin 4)) : Finset _) : Set _) := by
  rintro ⟨⟨p1, p2⟩, k⟩ hp ⟨⟨q1, q2⟩, j⟩ hq heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true,
    squareQuad, Finset.mem_Icc] at hp hq
  fin_cases k <;> fin_cases j <;> simp only [rotQuad, Prod.mk.injEq] at heq <;>
    rcases heq with ⟨h1, h2⟩ <;> ext <;> dsimp only at * <;> omega

private lemma image_rotQuad_squareQuad (N : ℕ) :
    (squareQuad N ×ˢ (Finset.univ : Finset (Fin 4))).image (fun x ↦ rotQuad x.1 x.2) =
      (Complex.latticeBox N).erase (0, 0) := by
  ext ⟨x, y⟩; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_erase, Complex.mem_latticeBox_iff, Complex.latticeLInf_def, squareQuad,
    Finset.mem_Icc, ne_eq, Prod.mk.injEq, max_le_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨m, n⟩, k⟩, ⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, heq⟩
    fin_cases k <;> simp only [rotQuad, Prod.mk.injEq] at heq <;>
      rcases heq with ⟨rfl, rfl⟩ <;> dsimp only at * <;> exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, ⟨hx, hy⟩⟩
    by_cases h1 : 0 < x ∧ 0 ≤ y
    · exact ⟨((x, y), 0), by dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
    · by_cases h2 : 0 ≤ x ∧ y < 0
      · exact ⟨((-y, x), 3),
          by dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp [rotQuad]⟩
      · by_cases h3 : x ≤ 0 ∧ 0 < y
        · exact ⟨((y, -x), 1),
            by dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp [rotQuad]⟩
        · exact ⟨((-x, -y), 2),
            by dsimp only; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp [rotQuad]⟩

/-- Nonzero lattice points `Complex.squareLatticePoint a p` vanish nowhere off `(0, 0)` when
`a ≠ 0`. -/
theorem squareLatticePoint_ne_zero {a : ℝ} (ha : a ≠ 0) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    Complex.squareLatticePoint a p ≠ 0 := by
  intro hz; apply hp; refine Prod.ext ?_ ?_
  · have hre := congrArg Complex.re hz; rw [Complex.squareLatticePoint_re, Complex.zero_re] at hre
    exact Int.cast_injective (α := ℝ) (by simpa using (mul_eq_zero.mp hre).resolve_left ha)
  · have him := congrArg Complex.im hz; rw [Complex.squareLatticePoint_im, Complex.zero_im] at him
    exact Int.cast_injective (α := ℝ) (by simpa using (mul_eq_zero.mp him).resolve_left ha)

/-- Four-fold rotational symmetry cancels the first and second inverse-power sums on
`(Complex.latticeBox N).erase (0, 0)`. -/
theorem sum_latticeBox_erase_inv_pow {a : ℝ} (ha : a ≠ 0) (N : ℕ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    ∑ p ∈ (Complex.latticeBox N).erase (0, 0), ((Complex.squareLatticePoint a p)⁻¹) ^ k = 0 := by
  rw [← image_rotQuad_squareQuad N, Finset.sum_image (rotQuad_injOn_squareQuad N),
    Finset.sum_product]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [squareQuad, Finset.mem_product, Finset.mem_Icc] at hp
  have hw := squareLatticePoint_ne_zero ha fun h ↦ by
    have := congrArg Prod.fst h; rw [this] at hp; omega
  simp_rw [squareLatticePoint_rotQuad, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two, Complex.I_sq,
    neg_one_mul, Fin.isValue, show ((3 : Fin 4) : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
  rcases hk with rfl | rfl <;> field_simp [hw, Complex.I_ne_zero]
  · ring
  · rw [Complex.I_sq]; ring

private lemma sum_div_squareLatticePoint_eq_zero {a : ℝ} {S : Finset (ℤ × ℤ)}
    (h1 : ∑ p ∈ S, ((Complex.squareLatticePoint a p)⁻¹) ^ 1 = 0)
    (h2 : ∑ p ∈ S, ((Complex.squareLatticePoint a p)⁻¹) ^ 2 = 0) (z : ℂ) :
    ∑ p ∈ S, (z / Complex.squareLatticePoint a p +
      z ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) = 0 := by
  rw [Finset.sum_add_distrib, show (∑ p ∈ S, z / Complex.squareLatticePoint a p) =
      z * ∑ p ∈ S, ((Complex.squareLatticePoint a p)⁻¹) ^ 1 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_one, div_eq_mul_inv],
    show (∑ p ∈ S, z ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) =
      (z ^ 2 / 2) * ∑ p ∈ S, ((Complex.squareLatticePoint a p)⁻¹) ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inv_pow]; ring,
    h1, h2, mul_zero, mul_zero, add_zero]

/-- Symmetric four-fold truncated Weierstrass product for the square lattice `a (ℤ + i ℤ)`. -/
def weierstrassSquareProdN (a : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  z * ∏ p ∈ Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 0 (N : ℤ),
    (1 - (z / Complex.squareLatticePoint a p) ^ 4)

/-- Definitional equation for `weierstrassSquareProdN`. -/
theorem weierstrassSquareProdN_def (a : ℝ) (N : ℕ) (z : ℂ) :
    weierstrassSquareProdN a N z = z * ∏ p ∈ Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 0 (N : ℤ),
      (1 - (z / Complex.squareLatticePoint a p) ^ 4) := by rfl

/-- Evaluation of `weierstrassSquareProdN`. -/
@[simp, grind =]
theorem weierstrassSquareProdN_apply (a : ℝ) (N : ℕ) (z : ℂ) :
    weierstrassSquareProdN a N z = z * ∏ p ∈ Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 0 (N : ℤ),
      (1 - (z / Complex.squareLatticePoint a p) ^ 4) := by rfl

/-- Equivalence between `weierstrassSquareProdN` and the full symmetric Weierstrass genus-2
product over `(Complex.latticeBox N).erase (0, 0)`. -/
theorem weierstrassSquareProdN_eq_latticeBox {a : ℝ} (ha : a ≠ 0) (N : ℕ) (z : ℂ) :
    weierstrassSquareProdN a N z = z * ∏ p ∈ (Complex.latticeBox N).erase (0, 0),
      (1 - z / Complex.squareLatticePoint a p) * Complex.exp (z / Complex.squareLatticePoint a p +
        z ^ 2 / (2 * Complex.squareLatticePoint a p ^ 2)) := by
  rw [weierstrassSquareProdN_apply]; congr 1
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, sum_div_squareLatticePoint_eq_zero
    (sum_latticeBox_erase_inv_pow ha N (Or.inl rfl))
    (sum_latticeBox_erase_inv_pow ha N (Or.inr rfl)) z, Complex.exp_zero, mul_one]
  change ∏ p ∈ squareQuad N, (1 - (z / Complex.squareLatticePoint a p) ^ 4) = _
  rw [← image_rotQuad_squareQuad N, Finset.prod_image (rotQuad_injOn_squareQuad N),
    Finset.prod_product]; refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [squareQuad, Finset.mem_product, Finset.mem_Icc] at hp
  have hw := squareLatticePoint_ne_zero ha fun h ↦ by
    have := congrArg Prod.fst h; rw [this] at hp; omega
  simp_rw [squareLatticePoint_rotQuad, Fin.prod_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Fin.val_two, Complex.I_sq,
    neg_one_mul, Fin.isValue, show ((3 : Fin 4) : ℕ) = 2 + 1 from rfl, pow_add, pow_one]
  field_simp [hw, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Principal-branch logarithmic bound `‖log (1 - u)‖ ≤ 2 * ‖u‖` for `‖u‖ ≤ 1 / 2`. -/
theorem norm_log_one_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) : ‖Complex.log (1 - u)‖ ≤ 2 * ‖u‖ := by
  have hd : ∀ t ∈ closedBall (0 : ℂ) (1 / 2),
      HasDerivAt (fun s ↦ Complex.log (1 - s)) (-1 / (1 - t)) t := fun t ht ↦ by
    have hre : 0 < (1 - t).re := by
      have := (Complex.abs_re_le_norm t).trans (mem_closedBall_zero_iff.mp ht)
      rw [sub_re, one_re]; linarith [le_abs_self t.re]
    exact ((hasDerivAt_id t).const_sub 1).clog (Or.inl hre)
  have hb : ∀ t ∈ closedBall (0 : ℂ) (1 / 2),
      ‖deriv (fun s ↦ Complex.log (1 - s)) t‖ ≤ 2 := fun t ht ↦ by
    rw [(hd t ht).deriv, norm_div, norm_neg, norm_one]
    have h1t : 1 / 2 ≤ ‖1 - t‖ := by
      have := norm_sub_norm_le (1 : ℂ) t; simp only [norm_one] at this
      linarith [mem_closedBall_zero_iff.mp ht]
    exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) h1t).trans (by norm_num)
  simpa [Complex.log_one] using
    (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hd t ht).differentiableAt) hb
      (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2)) (mem_closedBall_zero_iff.mpr hu)

/-- Complex exponential Lipschitz bound on `closedBall 0 B`. -/
theorem norm_exp_sub_exp_le {B : ℝ} {w₁ w₂ : ℂ} (h1 : ‖w₁‖ ≤ B) (h2 : ‖w₂‖ ≤ B) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ Real.exp B * ‖w₁ - w₂‖ :=
  (convex_closedBall (0 : ℂ) B).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Complex.differentiableAt_exp)
    (fun t ht ↦ by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm t).trans (mem_closedBall_zero_iff.mp ht)))
    (mem_closedBall_zero_iff.mpr h2) (mem_closedBall_zero_iff.mpr h1)

/-- Uniform convergence on `ball 0 R` of canonical finite products from logarithmic Cauchy
tail bounds. -/
theorem tendstoUniformlyOn_ball_of_log_cauchy {α : Type*} [DecidableEq α] {box : ℕ → Finset α}
    (hmono : ∀ {m n}, m ≤ n → box m ⊆ box n) {base : ℂ → ℂ} (hbase : Continuous base)
    {fac : α → ℂ → ℂ} (hfac : ∀ p, Differentiable ℂ (fac p)) {R : ℝ} (hR : 0 < R) (N₀ : ℕ)
    (tail : ℕ → ℝ) (htail : Tendsto tail atTop (𝓝 0))
    (hhalf : ∀ {m n} (_ : N₀ ≤ m) (_ : m ≤ n) {z : ℂ}, z ∈ ball 0 R →
      ∀ p ∈ box n \ box m, ‖fac p z - 1‖ ≤ 1 / 2)
    (hsum : ∀ {m n} (_ : N₀ ≤ m) (_ : m ≤ n) {z : ℂ}, z ∈ ball 0 R →
      ‖∑ p ∈ box n \ box m, Complex.log (fac p z)‖ ≤ tail m) :
    let P : ℕ → ℂ → ℂ := fun N z ↦ base z * ∏ p ∈ box N, fac p z
    let L : ℂ → ℂ := fun z ↦ limUnder atTop (fun N ↦ P N z)
    TendstoUniformlyOn P L atTop (ball 0 R) ∧
      ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (ball 0 R) ∧
        ∀ z ∈ ball (0 : ℂ) R, L z = P N₀ z * Complex.exp (S z) := by
  intro P L; let fN : ℕ → ℂ → ℂ := fun N z ↦ ∑ p ∈ box N \ box N₀, Complex.log (fac p z)
  have hsdiff_eq : ∀ {m n}, N₀ ≤ m → (box n \ box N₀) \ (box m \ box N₀) = box n \ box m :=
    fun hm ↦ by ext p; simp only [Finset.mem_sdiff]; have := @hmono _ _ hm p; tauto
  have huc : UniformCauchySeqOn fN atTop (ball 0 R) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine ⟨max N₀ N₁, fun m hm n hn z hz ↦ ?_⟩
    have hmn : ∀ (u v : ℕ), N₀ ≤ u → N₁ ≤ u → u ≤ v → ‖fN v z - fN u z‖ < ε :=
      fun u v hu hu1 huv ↦ by
        dsimp only [fN]
        rw [← Finset.sum_sdiff_eq_sub (Finset.sdiff_subset_sdiff (hmono huv) Subset.rfl),
          hsdiff_eq hu]
        have hlt := hN₁ u hu1; rw [Real.dist_eq, sub_zero, abs_lt] at hlt
        exact (hsum hu huv hz).trans_lt hlt.2
    rw [dist_eq_norm]; rcases le_total m n with h | h
    · rw [norm_sub_rev]; exact hmn m n ((le_max_left _ _).trans hm) ((le_max_right _ _).trans hm) h
    · exact hmn n m ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) h
  let S : ℂ → ℂ := fun z ↦ limUnder atTop (fun N ↦ fN N z)
  have hS_unif : TendstoUniformlyOn fN S atTop (ball 0 R) :=
    huc.tendstoUniformlyOn_of_tendsto fun _ hz ↦ (huc.cauchySeq hz).tendsto_limUnder
  have hfN_diff : ∀ N ≥ N₀, DifferentiableOn ℂ (fN N) (ball 0 R) := fun N hN z hz ↦
    (DifferentiableAt.fun_sum fun p hp ↦ (hfac p z).clog (Or.inl (by
      have := (Complex.abs_re_le_norm _).trans (hhalf le_rfl hN hz p hp)
      rw [sub_re, one_re] at this; linarith [(abs_le.mp this).1]))).differentiableWithinAt
  have hS_diff : DifferentiableOn ℂ S (ball 0 R) :=
    hS_unif.tendstoLocallyUniformlyOn.differentiableOn (eventually_atTop.mpr ⟨N₀, hfN_diff⟩)
      isOpen_ball
  have hPN₀_cont : Continuous (P N₀) := by
    change Continuous fun z ↦ base z * ∏ p ∈ box N₀, fac p z
    have : ∀ p ∈ box N₀, Continuous (fac p) := fun p _ ↦ (hfac p).continuous; fun_prop
  obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hPN₀_cont.norm.continuousOn
  let M₀ : ℝ := max 0 ‖P N₀ w_max‖; let B : ℝ := max 0 (tail N₀)
  have hM₀ : ∀ z ∈ ball (0 : ℂ) R, ‖P N₀ z‖ ≤ M₀ := fun z hz ↦
    (hw_max (ball_subset_closedBall hz)).trans (le_max_right _ _)
  have hS_bd : ∀ z ∈ ball (0 : ℂ) R, ‖S z‖ ≤ B := fun z hz ↦
    le_of_tendsto (hS_unif.tendsto_at hz).norm
      (eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hsum le_rfl hN hz).trans (le_max_right _ _)⟩)
  have hP_split : ∀ N ≥ N₀, ∀ z ∈ ball (0 : ℂ) R, P N z = P N₀ z * Complex.exp (fN N z) := by
    intro N hN z hz; dsimp only [P, fN]; rw [mul_assoc]; congr 1
    conv_lhs =>
      rw [← Finset.union_sdiff_of_subset (hmono hN), Finset.prod_union Finset.disjoint_sdiff]
    congr 1; rw [Complex.exp_sum]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hne : fac p z ≠ 0 := fun h0 ↦ by
      have : ‖fac p z - 1‖ = 1 := by rw [h0, zero_sub, norm_neg, norm_one]
      linarith [hhalf le_rfl hN hz p hp]
    exact (Complex.exp_log hne).symm
  have hP_unif : TendstoUniformlyOn P (fun z ↦ P N₀ z * Complex.exp (S z)) atTop (ball 0 R) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; let K : ℝ := M₀ * Real.exp B + 1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hS_unif)
      (ε / (2 * K)) (by positivity))
    refine eventually_atTop.mpr ⟨max N₀ N₂, fun N hN z hz ↦ ?_⟩
    have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    rw [hP_split N hNN₀ z hz, dist_eq_norm, norm_sub_rev, ← mul_sub, norm_mul]
    have h1 := norm_exp_sub_exp_le ((hsum le_rfl hNN₀ hz).trans (le_max_right _ _)) (hS_bd z hz)
    have h2 : ‖fN N z - S z‖ ≤ ε / (2 * K) := by
      rw [← norm_sub_rev, ← dist_eq_norm]; exact (hN₂ N ((le_max_right _ _).trans hN) z hz).le
    calc ‖P N₀ z‖ * ‖Complex.exp (fN N z) - Complex.exp (S z)‖
        ≤ (M₀ * Real.exp B) * (ε / (2 * K)) := by
          rw [mul_assoc]
          exact mul_le_mul (hM₀ z hz) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (norm_nonneg _) (le_max_left _ _)
      _ ≤ K * (ε / (2 * K)) := by dsimp only [K]; gcongr; linarith [Real.exp_pos B]
      _ = ε / 2 := by field_simp [show K ≠ 0 by positivity]
      _ < ε := half_lt_self hε
  have hlim : ∀ z ∈ ball (0 : ℂ) R, L z = P N₀ z * Complex.exp (S z) := fun z hz ↦
    (hP_unif.tendsto_at hz).limUnder_eq
  exact ⟨hP_unif.congr_right fun z hz ↦ (hlim z hz).symm, S,
    hS_diff.analyticOnNhd isOpen_ball, hlim⟩

private lemma squareQuad_mono {M N : ℕ} (h : M ≤ N) : squareQuad M ⊆ squareQuad N := fun _ hp ↦ by
  simp only [squareQuad, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega

/-- Telescoping bound for inverse `ℓ^∞` powers across nested `ℤ × ℤ` shells. -/
theorem sum_shell_inv_pow_le {box : ℕ → Finset (ℤ × ℤ)}
    (hmono : ∀ {m n}, m ≤ n → box m ⊆ box n) (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hshell : ∀ j ≥ 1, ∑ p ∈ box (j + 1) \ box j, (((Complex.latticeLInf p : ℝ)) ^ k)⁻¹ ≤
      c * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹))
    {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ p ∈ box M \ box N, (((Complex.latticeLInf p : ℝ)) ^ k)⁻¹ ≤ c / (N : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have htel : ∀ m : ℕ, ∑ p ∈ box (N + m) \ box N, (((Complex.latticeLInf p : ℝ)) ^ k)⁻¹ ≤
      c * ((N : ℝ)⁻¹ - ((N + m : ℕ) : ℝ)⁻¹) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : box (N + (m + 1)) \ box N =
          (box (N + m) \ box N) ∪ (box (N + m + 1) \ box (N + m)) := by
        ext p; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hm : p ∈ box (N + m) then Or.inl ⟨hm, h2⟩ else Or.inr ⟨h1, hm⟩,
          fun h ↦ h.elim (fun h1 ↦ ⟨hmono (Nat.le_succ _) h1.1, h1.2⟩)
            (fun h2 ↦ ⟨h2.1, fun hpN ↦ h2.2 (hmono (Nat.le_add_right _ _) hpN)⟩)⟩
      have hdj : Disjoint (box (N + m) \ box N) (box (N + m + 1) \ box (N + m)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hst := hshell (N + m) (by omega)
      rw [show ((N + m + 1 : ℕ) : ℝ) = ((N + (m + 1) : ℕ) : ℝ) from
        congrArg Nat.cast (Nat.add_assoc N m 1).symm] at hst
      rw [hsplit, Finset.sum_union hdj]; linarith
  exact (htel m).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))) hc)

/-- Elementary telescoping inequality `(j + 1) * ((j + 1) ^ k)⁻¹ ≤ j⁻¹ - (j + 1)⁻¹` for
`3 ≤ k` and `1 ≤ j`. -/
theorem inv_pow_le_inv_sub {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ := by
  have hp1 : (0 : ℝ) < j := by exact_mod_cast hj
  have hp2 : (0 : ℝ) < (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
  have h1 : ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ k)⁻¹ = (((j + 1 : ℕ) : ℝ) ^ (k - 1))⁻¹ := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    field_simp [hp2.ne']
  rw [h1, inv_sub_inv hp1.ne' hp2.ne',
    show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, one_div]
  refine inv_anti₀ (mul_pos hp1 hp2) ?_
  have h12 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
  calc (j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by rw [sq]; gcongr
    _ ≤ ((j + 1 : ℕ) : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos j) (by omega)

private lemma sum_squareQuad_sdiff_inv_pow_four {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ p ∈ squareQuad M \ squareQuad N, (((Complex.latticeLInf p : ℝ)) ^ 4)⁻¹ ≤ 2 / (N : ℝ) := by
  refine sum_shell_inv_pow_le squareQuad_mono 4 (by norm_num) (fun j hj ↦ ?_) hN hNM
  have hcard : (squareQuad (j + 1) \ squareQuad j).card = 2 * (j + 1) := by
    rw [Finset.card_sdiff_of_subset (squareQuad_mono (Nat.le_succ _))]
    have hc : ∀ n : ℕ, (squareQuad n).card = n * (n + 1) := fun n ↦ by
      simp only [squareQuad, Finset.card_product, Int.card_Icc]
      rw [show ((n : ℤ) + 1 - 1).toNat = n by omega, show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]
    rw [hc, hc, show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
      Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl (fun p hp ↦ by
      simp only [Finset.mem_sdiff, squareQuad, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Complex.latticeLInf_def, show max p.1.natAbs p.2.natAbs = j + 1 by omega]),
    Finset.sum_const, hcard, nsmul_eq_mul]
  exact (by push_cast; ring : ((2 * (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 4)⁻¹ =
      2 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ 4)⁻¹)).le.trans
    (mul_le_mul_of_nonneg_left (inv_pow_le_inv_sub (k := 4) (by omega) hj) (by norm_num))

private def weierstrassSquareLimit (a : ℝ) (z : ℂ) : ℂ :=
  limUnder atTop (fun N : ℕ ↦ weierstrassSquareProdN a N z)

private lemma weierstrassSquareLimit_ball_data {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) :
    let N₀ : ℕ := max 1 (Nat.ceil (2 * R / a) + 1)
    2 * R ≤ a * (N₀ : ℝ) ∧
    TendstoUniformlyOn (weierstrassSquareProdN a) (weierstrassSquareLimit a) atTop (ball 0 R) ∧
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R,
        weierstrassSquareLimit a z = weierstrassSquareProdN a N₀ z * Complex.exp (S z) := by
  intro N₀; have hN₀ : 1 ≤ N₀ := le_max_left _ _
  have hN₀_mul : 2 * R ≤ a * (N₀ : ℝ) := by
    have h1 := (div_le_iff₀' ha).mp (Nat.le_ceil (2 * R / a))
    have h2 : (Nat.ceil (2 * R / a) : ℝ) ≤ (N₀ : ℝ) :=
      by exact_mod_cast (Nat.le_succ _).trans (le_max_right _ _)
    nlinarith
  have hz_half : ∀ {m n} (_ : N₀ ≤ m) (_ : m ≤ n) {z : ℂ}, z ∈ ball (0 : ℂ) R →
      ∀ p ∈ squareQuad n \ squareQuad m, ‖z / Complex.squareLatticePoint a p‖ ≤ 1 / 2 := by
    intro m n hm _ z hz p hp
    have hlt : (m : ℝ) < (Complex.latticeLInf p : ℝ) := by
      simp only [Finset.mem_sdiff, squareQuad, Finset.mem_product, Finset.mem_Icc, not_and,
        not_le] at hp
      rw [Complex.latticeLInf_def]; exact_mod_cast (by
        by_cases h1 : p.1 ≤ (m : ℤ)
        · have := hp.2 ⟨hp.1.1.1, h1⟩ hp.1.2.1; omega
        · omega : m < max p.1.natAbs p.2.natAbs)
    have h2R : 2 * R < ‖Complex.squareLatticePoint a p‖ :=
      lt_of_le_of_lt (hN₀_mul.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) ha.le))
        ((mul_lt_mul_of_pos_left hlt ha).trans_le
          (Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p))
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖Complex.squareLatticePoint a p‖)]
    linarith [(mem_ball_zero_iff.mp hz).le]
  have htail : Tendsto (fun m : ℕ ↦ 4 * (R / a) ^ 4 * (2 / (m : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4 * (R / a) ^ 4)
  refine ⟨hN₀_mul, tendstoUniformlyOn_ball_of_log_cauchy squareQuad_mono continuous_id
    (fac := fun p z ↦ 1 - (z / Complex.squareLatticePoint a p) ^ 4) (fun p ↦ by fun_prop)
    (R := R) (by linarith) N₀ (fun m ↦ 4 * (R / a) ^ 4 * (2 / (m : ℝ))) htail
    (fun {m n} hm hmn {z} hz p hp ↦ by
      rw [show (1 - (z / Complex.squareLatticePoint a p) ^ 4) - 1 =
          -(z / Complex.squareLatticePoint a p) ^ 4 by ring, norm_neg, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hz_half hm hmn hz p hp) 4).trans (by norm_num))
    (fun {m n} hm hmn {z} hz ↦ (norm_sum_le _ _).trans (by
      calc ∑ p ∈ squareQuad n \ squareQuad m,
            ‖Complex.log (1 - (z / Complex.squareLatticePoint a p) ^ 4)‖
          ≤ ∑ p ∈ squareQuad n \ squareQuad m,
              4 * (R / a) ^ 4 * (((Complex.latticeLInf p : ℝ)) ^ 4)⁻¹ :=
            Finset.sum_le_sum fun p hp ↦ by
              have hlinf : (0 : ℝ) < (Complex.latticeLInf p : ℝ) := by
                have := (Finset.mem_sdiff.mp hp).1
                simp only [squareQuad, Finset.mem_product, Finset.mem_Icc] at this
                rw [Complex.latticeLInf_def]
                exact_mod_cast (by omega : 0 < max p.1.natAbs p.2.natAbs)
              have hpow : ‖(z / Complex.squareLatticePoint a p) ^ 4‖ ≤ 1 / 2 := by
                rw [norm_pow]
                exact (pow_le_pow_left₀ (norm_nonneg _) (hz_half hm hmn hz p hp) 4).trans
                  (by norm_num)
              refine (norm_log_one_sub_le hpow).trans ?_; rw [norm_pow, norm_div]
              have hdiv : ‖z‖ / ‖Complex.squareLatticePoint a p‖ ≤
                  R / (a * (Complex.latticeLInf p : ℝ)) :=
                div_le_div₀ (by positivity) (mem_ball_zero_iff.mp hz).le (mul_pos ha hlinf)
                  (Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p)
              calc 2 * (‖z‖ / ‖Complex.squareLatticePoint a p‖) ^ 4
                  ≤ 2 * (R / (a * (Complex.latticeLInf p : ℝ))) ^ 4 :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 4)
                      (by norm_num)
                _ = 2 * (R / a) ^ 4 * (((Complex.latticeLInf p : ℝ)) ^ 4)⁻¹ := by
                    rw [div_pow, mul_pow, div_mul_eq_div_div, div_eq_mul_inv, div_pow]; ring
                _ ≤ 4 * (R / a) ^ 4 * (((Complex.latticeLInf p : ℝ)) ^ 4)⁻¹ := by gcongr; norm_num
        _ ≤ 4 * (R / a) ^ 4 * (2 / (m : ℝ)) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
              (sum_squareQuad_sdiff_inv_pow_four (hN₀.trans hm) hmn) (by positivity)))⟩

private lemma tendstoLocallyUniformly_weierstrassSquareLimit {a : ℝ} (ha : 0 < a) :
    TendstoLocallyUniformly (weierstrassSquareProdN a) (weierstrassSquareLimit a) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  exact (weierstrassSquareLimit_ball_data ha (R := max r 1 + 1)
    (by linarith [le_max_right r 1])).2.1.mono (hr.trans fun z hz ↦ by
      rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hz, le_max_left r 1])

private lemma differentiable_weierstrassSquareLimit {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (weierstrassSquareLimit a) := by
  rw [← differentiableOn_univ]
  exact ((tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn
    (s := univ)).differentiableOn (Eventually.of_forall fun N ↦ by
      change DifferentiableOn ℂ (fun z : ℂ ↦ z * ∏ p ∈ squareQuad N, _) univ; fun_prop)
    isOpen_univ

private lemma deriv_weierstrassSquareLimit_zero {a : ℝ} (ha : 0 < a) :
    deriv (weierstrassSquareLimit a) 0 = 1 := by
  have ht := ((tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn
    (s := univ)).deriv (Eventually.of_forall fun N ↦ by
      change DifferentiableOn ℂ (fun z : ℂ ↦ z * ∏ p ∈ squareQuad N, _) univ; fun_prop)
    isOpen_univ
  have hN0 : ∀ N : ℕ, deriv (weierstrassSquareProdN a N) 0 = 1 := fun N ↦ by
    let q : ℂ → ℂ := fun z ↦ ∏ p ∈ squareQuad N, (1 - (z / Complex.squareLatticePoint a p) ^ 4)
    have hq : DifferentiableAt ℂ q 0 := by dsimp only [q]; fun_prop
    have hd : HasDerivAt (weierstrassSquareProdN a N) (1 * q 0 + 0 * deriv q 0) 0 := by
      change HasDerivAt (fun z ↦ id z * q z) _ 0; exact (hasDerivAt_id (0 : ℂ)).mul hq.hasDerivAt
    rw [hd.deriv, zero_mul, add_zero, one_mul]; exact Finset.prod_eq_one fun _ _ ↦ by norm_num
  have h0 := ht.tendsto_at (mem_univ (0 : ℂ)); dsimp only [Function.comp_def] at h0
  rw [show (fun N : ℕ ↦ deriv (weierstrassSquareProdN a N) 0) = fun _ ↦ 1 from funext hN0] at h0
  exact tendsto_nhds_unique h0 tendsto_const_nhds

private lemma weierstrassSquareLimit_I_mul {a : ℝ} (ha : 0 < a) (z : ℂ) :
    weierstrassSquareLimit a (Complex.I * z) = Complex.I * weierstrassSquareLimit a z := by
  have h1 := ((tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn
    (s := univ)).tendsto_at (mem_univ (Complex.I * z))
  have h2 := (((tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn
    (s := univ)).tendsto_at (mem_univ z)).const_mul Complex.I
  have heq : ∀ N : ℕ, weierstrassSquareProdN a N (Complex.I * z) =
      Complex.I * weierstrassSquareProdN a N z := fun N ↦ by
    simp only [weierstrassSquareProdN_apply]
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; norm_num
    simp_rw [fun p ↦ show 1 - (Complex.I * z / Complex.squareLatticePoint a p) ^ 4 =
      1 - (z / Complex.squareLatticePoint a p) ^ 4 by rw [mul_div_assoc, mul_pow, hI4, one_mul]]
    ring
  simp_rw [heq] at h1; exact tendsto_nhds_unique h1 h2

/-- Polynomial factorization of `weierstrassSquareProdN a N₀` over `Complex.latticeBox N₀`. -/
theorem weierstrassSquareProdN_eq_mul_latticeBox {a : ℝ} (ha : a ≠ 0) (N₀ : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ,
      weierstrassSquareProdN a N₀ z =
        c * ∏ p ∈ Complex.latticeBox N₀, (z - Complex.squareLatticePoint a p) := by
  refine ⟨∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-Complex.squareLatticePoint a p)⁻¹,
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      inv_ne_zero (neg_ne_zero.mpr (squareLatticePoint_ne_zero ha (Finset.mem_erase.mp hp).1)),
    fun z ↦ ?_⟩
  rw [weierstrassSquareProdN_eq_latticeBox ha N₀ z, Finset.prod_mul_distrib, ← Complex.exp_sum,
    sum_div_squareLatticePoint_eq_zero (sum_latticeBox_erase_inv_pow ha N₀ (Or.inl rfl))
      (sum_latticeBox_erase_inv_pow ha N₀ (Or.inr rfl)) z, Complex.exp_zero, mul_one]
  have hc : ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (1 - z / Complex.squareLatticePoint a p) =
      (∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (-Complex.squareLatticePoint a p)⁻¹) *
        ∏ p ∈ (Complex.latticeBox N₀).erase (0, 0), (z - Complex.squareLatticePoint a p) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hw := squareLatticePoint_ne_zero ha (Finset.mem_erase.mp hp).1; field_simp [hw]; ring
  rw [hc,
    ← Finset.mul_prod_erase (Complex.latticeBox N₀) (fun p ↦ z - Complex.squareLatticePoint a p)
      (Complex.mem_latticeBox_iff.mpr (by simp [Complex.latticeLInf_def])) (a := (0, 0)),
    Complex.squareLatticePoint_apply]
  simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, sub_zero]; ring

private lemma weierstrassSquareLimit_zeros_and_order {a : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, weierstrassSquareLimit a z = 0 ↔ ∃ p : ℤ × ℤ, z = Complex.squareLatticePoint a p) ∧
    (∀ p : ℤ × ℤ, deriv (weierstrassSquareLimit a) (Complex.squareLatticePoint a p) ≠ 0) := by
  refine ⟨fun z ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨_, _, S, _, heq⟩ :=
      weierstrassSquareLimit_ball_data ha (show 1 ≤ ‖z‖ + 2 by linarith [norm_nonneg z])
    set N₀ := max 1 (Nat.ceil (2 * (‖z‖ + 2) / a) + 1); refine ⟨fun hz ↦ ?_, ?_⟩
    · rw [heq z (mem_ball_zero_iff.mpr (by linarith)), mul_eq_zero] at hz
      obtain ⟨c, hc_ne, hc_eq⟩ := weierstrassSquareProdN_eq_mul_latticeBox ha.ne' N₀
      have hp := hz.resolve_right (Complex.exp_ne_zero _)
      rw [hc_eq z, mul_eq_zero, Finset.prod_eq_zero_iff] at hp
      rcases hp with h0 | ⟨p, _, hp⟩
      · exact absurd h0 hc_ne
      · exact ⟨p, sub_eq_zero.mp hp⟩
    · rintro ⟨p, rfl⟩
      have h1 := ((tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn
        (s := univ)).tendsto_at (mem_univ (Complex.squareLatticePoint a p))
      have hev : ∀ᶠ N in atTop, weierstrassSquareProdN a N (Complex.squareLatticePoint a p) = 0 :=
        eventually_atTop.mpr ⟨Complex.latticeLInf p, fun N hN ↦ by
          obtain ⟨c, _, hc_eq⟩ := weierstrassSquareProdN_eq_mul_latticeBox ha.ne' N
          rw [hc_eq, mul_eq_zero, Finset.prod_eq_zero_iff]
          exact Or.inr ⟨p, Complex.mem_latticeBox_iff.mpr hN, sub_self _⟩⟩
      exact tendsto_nhds_unique (h1.congr' hev) tendsto_const_nhds
  · let z₀ := Complex.squareLatticePoint a p
    obtain ⟨hN₀_mul, _, S, hS_an, heq⟩ :=
      weierstrassSquareLimit_ball_data ha (show 1 ≤ ‖z₀‖ + 2 by linarith [norm_nonneg z₀])
    set N₀ := max 1 (Nat.ceil (2 * (‖z₀‖ + 2) / a) + 1)
    have hzm : z₀ ∈ ball (0 : ℂ) (‖z₀‖ + 2) := mem_ball_zero_iff.mpr (by linarith)
    have hp_box : p ∈ Complex.latticeBox N₀ := Complex.mem_latticeBox_iff.mpr (by
      have := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p
      exact_mod_cast le_of_mul_le_mul_left (by linarith [norm_nonneg z₀] :
        a * (Complex.latticeLInf p : ℝ) ≤ a * (N₀ : ℝ)) ha)
    obtain ⟨c, hc_ne, hc_eq⟩ := weierstrassSquareProdN_eq_mul_latticeBox ha.ne' N₀
    let Q : ℂ → ℂ := fun w ↦
      c * (∏ q ∈ (Complex.latticeBox N₀).erase p, (w - Complex.squareLatticePoint a q)) *
        Complex.exp (S w)
    have hQ_diff : DifferentiableAt ℂ Q z₀ := by
      have hS_diff : DifferentiableAt ℂ S z₀ := (hS_an z₀ hzm).differentiableAt
      change DifferentiableAt ℂ (fun w ↦
        c * (∏ q ∈ (Complex.latticeBox N₀).erase p, (w - Complex.squareLatticePoint a q)) *
          Complex.exp (S w)) z₀; fun_prop
    have hQ_ne : Q z₀ ≠ 0 := mul_ne_zero (mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun q hq ↦
      sub_ne_zero.mpr fun heq_q ↦ Finset.ne_of_mem_erase hq
        (Complex.squareLatticePoint_injective ha heq_q.symm))) (Complex.exp_ne_zero _)
    have hev_eq : weierstrassSquareLimit a =ᶠ[𝓝 z₀] fun w ↦ (w - z₀) * Q w := by
      filter_upwards [isOpen_ball.mem_nhds hzm] with w hw
      rw [heq w hw, hc_eq w, ← Finset.mul_prod_erase _ _ hp_box]; dsimp only [Q, z₀]; ring
    have hd : HasDerivAt (fun w ↦ (w - z₀) * Q w) (1 * Q z₀ + (z₀ - z₀) * deriv Q z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul hQ_diff.hasDerivAt
    rw [hev_eq.deriv_eq, hd.deriv]; simpa using hQ_ne

/-- The complement of any uniformly discrete subset of `ℂ` is dense in `ℂ`. -/
theorem dense_compl_of_isUniformlyDiscrete {S : Set ℂ} (hS : Metric.IsUniformlyDiscrete S) :
    Dense Sᶜ := by
  rw [Metric.dense_iff]; intro z r hr; obtain ⟨δ, hδ⟩ := hS
  have hinf : (ball z r).Infinite := by
    have hinj : Function.Injective (fun t : ℝ ↦ z + (t : ℂ)) :=
      fun _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)
    refine ((Set.Ioo_infinite hr).image hinj.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]; exact ht.2
  obtain ⟨w, hw_ball, hw_not⟩ := (hinf.sdiff ((hδ.finite_inter_closedBall z r).subset
    (inter_subset_inter_right _ ball_subset_closedBall))).nonempty
  exact ⟨w, hw_ball, fun hwS ↦ hw_not ⟨hwS, hw_ball⟩⟩

private lemma dense_compl_squareLattice {a : ℝ} (ha : 0 < a) :
    Dense {z : ℂ | ∀ p : ℤ × ℤ, z ≠ Complex.squareLatticePoint a p} := by
  have hud : Metric.IsUniformlyDiscrete (Set.range (Complex.squareLatticePoint a)) := by
    refine (Complex.isUniformlyDiscreteWith_span_int_I_mul (a := (a : ℂ))
      (Complex.ofReal_ne_zero.mpr ha.ne')).isUniformlyDiscrete.subset ?_
    rintro _ ⟨p, rfl⟩; rw [SetLike.mem_coe, Complex.mem_span_int_pair_iff]
    exact ⟨p.1, p.2, by rw [Complex.squareLatticePoint_apply]; ring⟩
  simpa only [Set.compl_def, Set.mem_range, not_exists, eq_comm (a := _)] using
    dense_compl_of_isUniformlyDiscrete hud

private lemma isOpen_compl_squareLattice {a : ℝ} (ha : 0 < a) :
    IsOpen {z : ℂ | ∀ p : ℤ × ℤ, z ≠ Complex.squareLatticePoint a p} := by
  rw [isOpen_iff_mem_nhds]; intro z hz
  have hev := Complex.eventually_ne_squareLatticePoint ha z
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with w hw; by_cases hwz : w = z; · subst hwz; exact hz
  · exact hw hwz

private lemma eq_of_dense_compl {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ z, (∀ p : ℤ × ℤ, z ≠ Complex.squareLatticePoint a p) → f z = g z) :
    ∀ z : ℂ, f z = g z := fun z ↦
  congrFun (hf.ext_on (dense_compl_squareLattice ha) hg (fun _ hx ↦ h _ hx)) z

/-- For `a > 0`, `Complex.squareLatticeSigma a` has nonvanishing derivative at `0`. -/
theorem deriv_squareLatticeSigma_zero_ne_zero {a : ℝ} (ha : 0 < a) :
    deriv (Complex.squareLatticeSigma a) 0 ≠ 0 := by
  have hσ_an : AnalyticAt ℂ (Complex.squareLatticeSigma a) 0 :=
    (Complex.differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ 0
      (mem_univ 0)
  obtain ⟨g, hgan, hg0, hfg⟩ := hσ_an.analyticOrderAt_eq_natCast.mp
    (by simpa using Complex.analyticOrderAt_squareLatticeSigma_lattice ha (0, 0) :
      analyticOrderAt (Complex.squareLatticeSigma a) 0 = (1 : ℕ))
  have hd : HasDerivAt (fun z : ℂ ↦ (z - 0) ^ 1 • g z) (g 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).sub_const 0).fun_mul hgan.differentiableAt.hasDerivAt
  rwa [(hd.congr_of_eventuallyEq hfg).deriv]

private lemma squareLatticeSigma_I_mul {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Complex.squareLatticeSigma a (Complex.I * z) = Complex.I * Complex.squareLatticeSigma a z := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set w : ℂ := z / (a : ℂ); set u : ℂ := w + (1 + Complex.I) / 2
  have hI_div : (Complex.I * z) / (a : ℂ) + (1 + Complex.I) / 2 = Complex.I * (u - Complex.I) := by
    dsimp only [u, w]; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring
  have hfe := jacobiTheta₂_functional_equation (Complex.I * (u - Complex.I)) Complex.I
  have hI_neg : (-Complex.I * Complex.I : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg, Complex.one_cpow]
  have hneg1_I : (-1 / Complex.I : ℂ) = Complex.I := by
    rw [show (-1 : ℂ) = Complex.I ^ 2 from Complex.I_sq.symm, sq,
      mul_div_cancel_right₀ _ Complex.I_ne_zero]
  have htheta_sub : jacobiTheta₂ (u - Complex.I) Complex.I =
      Complex.exp (Real.pi * Complex.I * (Complex.I + 2 * (u - Complex.I))) *
        jacobiTheta₂ u Complex.I := by
    have hper := jacobiTheta₂_add_left' (u - Complex.I) Complex.I; rw [sub_add_cancel] at hper
    rw [hper, ← mul_assoc, ← Complex.exp_add,
      show Real.pi * Complex.I * (Complex.I + 2 * (u - Complex.I)) +
        -(Real.pi : ℂ) * Complex.I * (Complex.I + 2 * (u - Complex.I)) = 0 by ring,
      Complex.exp_zero, one_mul]
  rw [hI_neg, div_one, one_mul, mul_div_cancel_left₀ _ Complex.I_ne_zero, hneg1_I,
    htheta_sub] at hfe
  rw [Complex.squareLatticeSigma_def, Complex.squareLatticeSigma_def, hI_div, hfe,
    show (Complex.I * z) / (a : ℂ) = Complex.I * w by dsimp only [w]; ring]
  have hI_exp : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [show (Real.pi * Complex.I / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]; simp
  calc Complex.exp ((Real.pi / 2 : ℂ) * (Complex.I * w) ^ 2 +
          Real.pi * Complex.I * (Complex.I * w)) *
        (Complex.exp (-Real.pi * Complex.I * (Complex.I * (u - Complex.I)) ^ 2 / Complex.I) *
          (Complex.exp (Real.pi * Complex.I * (Complex.I + 2 * (u - Complex.I))) *
            jacobiTheta₂ u Complex.I))
      = Complex.exp ((Real.pi * Complex.I / 2) +
          ((Real.pi / 2 : ℂ) * w ^ 2 + Real.pi * Complex.I * w)) * jacobiTheta₂ u Complex.I := by
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; dsimp only [u]
        field_simp [Complex.I_ne_zero]; ring_nf
        simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring_nf
    _ = Complex.I * (Complex.exp ((Real.pi / 2 : ℂ) * w ^ 2 + Real.pi * Complex.I * w) *
          jacobiTheta₂ u Complex.I) := by rw [Complex.exp_add, ← hI_exp]; ring

private lemma squareLatticeSigma_shift_basis {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Complex.squareLatticeSigma a (z + (a : ℂ)) =
      -Complex.exp (Real.pi / 2 + Real.pi * (z / (a : ℂ))) * Complex.squareLatticeSigma a z ∧
    Complex.squareLatticeSigma a (z + Complex.I * (a : ℂ)) =
      -Complex.exp (Real.pi / 2 - Real.pi * Complex.I * (z / (a : ℂ))) *
        Complex.squareLatticeSigma a z := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'; refine ⟨?_, ?_⟩
  · rw [Complex.squareLatticeSigma_def, Complex.squareLatticeSigma_def,
      show (z + (a : ℂ)) / (a : ℂ) = z / (a : ℂ) + 1 by field_simp [haC],
      show z / (a : ℂ) + 1 + (1 + Complex.I) / 2 = (z / (a : ℂ) + (1 + Complex.I) / 2) + 1 by ring,
      jacobiTheta₂_add_left,
      show (Real.pi / 2 : ℂ) * (z / (a : ℂ) + 1) ^ 2 + Real.pi * Complex.I * (z / (a : ℂ) + 1) =
        Real.pi * Complex.I + (Real.pi / 2 + Real.pi * (z / (a : ℂ))) +
        ((Real.pi / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + Real.pi * Complex.I * (z / (a : ℂ))) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · rw [Complex.squareLatticeSigma_def, Complex.squareLatticeSigma_def,
      show (z + Complex.I * (a : ℂ)) / (a : ℂ) = z / (a : ℂ) + Complex.I by field_simp [haC],
      show z / (a : ℂ) + Complex.I + (1 + Complex.I) / 2 =
        (z / (a : ℂ) + (1 + Complex.I) / 2) + Complex.I by ring,
      jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add,
      show ((Real.pi / 2 : ℂ) * (z / (a : ℂ) + Complex.I) ^ 2 +
          Real.pi * Complex.I * (z / (a : ℂ) + Complex.I)) +
        (-Real.pi * Complex.I * (Complex.I + 2 * (z / (a : ℂ) + (1 + Complex.I) / 2))) =
        -(Real.pi * Complex.I) + (Real.pi / 2 - Real.pi * Complex.I * (z / (a : ℂ))) +
        ((Real.pi / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + Real.pi * Complex.I * (z / (a : ℂ))) by
          ring_nf; rw [Complex.I_sq]; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

private lemma deriv_logDeriv_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    deriv (logDeriv f) z = (deriv (deriv f) z * f z - deriv f z ^ 2) / f z ^ 2 := by
  have hd1 := ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv z
    (mem_univ z)).differentiableAt.hasDerivAt
  rw [show logDeriv f = deriv f / f from rfl, (hd1.div (hf z).hasDerivAt hz).deriv]; ring

private lemma deriv_logDeriv_weierstrassSquareLimit_periodic {a : ℝ} (ha : 0 < a)
    (q : ℤ × ℤ) (hq : Complex.latticeLInf q ≤ 1) {z : ℂ}
    (hz : ∀ p : ℤ × ℤ, z ≠ Complex.squareLatticePoint a p) :
    deriv (logDeriv (weierstrassSquareLimit a)) (z + Complex.squareLatticePoint a q) =
      deriv (logDeriv (weierstrassSquareLimit a)) z := by
  let W := weierstrassSquareLimit a; let WN := weierstrassSquareProdN a
  have hW_diff : Differentiable ℂ W := differentiable_weierstrassSquareLimit ha
  have hWN_diff : ∀ N : ℕ, Differentiable ℂ (WN N) := fun N ↦ by
    change Differentiable ℂ (fun w ↦ w * ∏ p ∈ squareQuad N, _); fun_prop
  have ht0 :=
    (tendstoLocallyUniformly_weierstrassSquareLimit ha).tendstoLocallyUniformlyOn (s := univ)
  have ht1 := ht0.deriv (Eventually.of_forall fun N ↦ (hWN_diff N).differentiableOn) isOpen_univ
  have ht2 := ht1.deriv (Eventually.of_forall fun N ↦
    ((hWN_diff N).differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn) isOpen_univ
  have hL2_tend : ∀ {w : ℂ}, (∀ p : ℤ × ℤ, w ≠ Complex.squareLatticePoint a p) →
      Tendsto (fun N : ℕ ↦ deriv (logDeriv (WN N)) w) atTop (𝓝 (deriv (logDeriv W) w)) :=
    fun {w} hw ↦ by
      have hW_ne : W w ≠ 0 :=
        mt ((weierstrassSquareLimit_zeros_and_order ha).1 w).mp (by push Not; exact hw)
      rw [deriv_logDeriv_eq hW_diff hW_ne]
      exact ((((ht2.tendsto_at (mem_univ w)).mul (ht0.tendsto_at (mem_univ w))).sub
          ((ht1.tendsto_at (mem_univ w)).pow 2)).div
          ((ht0.tendsto_at (mem_univ w)).pow 2) (pow_ne_zero 2 hW_ne)).congr' (by
        filter_upwards [(ht0.tendsto_at (mem_univ w)).eventually_ne hW_ne] with N hN
        exact (deriv_logDeriv_eq (hWN_diff N) hN).symm)
  have hWN_L2 : ∀ (N : ℕ) {w : ℂ}, (∀ p : ℤ × ℤ, w ≠ Complex.squareLatticePoint a p) →
      deriv (logDeriv (WN N)) w =
        ∑ p ∈ Complex.latticeBox N, -((w - Complex.squareLatticePoint a p) ^ 2)⁻¹ :=
    fun N {w} hw ↦ by
      obtain ⟨c, hc_ne, hc_eq⟩ := weierstrassSquareProdN_eq_mul_latticeBox ha.ne' N
      have hev : logDeriv (WN N) =ᶠ[𝓝 w]
          fun u ↦ ∑ p ∈ Complex.latticeBox N, (u - Complex.squareLatticePoint a p)⁻¹ := by
        filter_upwards [(isOpen_compl_squareLattice ha).mem_nhds hw] with u hu
        rw [show WN N = fun x ↦ c * ∏ p ∈ Complex.latticeBox N, (x - Complex.squareLatticePoint a p)
            from funext hc_eq, logDeriv_const_mul _ _ hc_ne,
          logDeriv_fun_prod (fun p _ ↦ sub_ne_zero.mpr (hu p)) (fun _ _ ↦ by fun_prop)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [logDeriv_apply]
        change deriv (fun x ↦ x - Complex.squareLatticePoint a p) u /
          (u - Complex.squareLatticePoint a p) = _
        rw [deriv_sub_const, deriv_id'', one_div]
      have hd_sum : HasDerivAt
          (fun u ↦ ∑ p ∈ Complex.latticeBox N, (u - Complex.squareLatticePoint a p)⁻¹)
          (∑ p ∈ Complex.latticeBox N, -((w - Complex.squareLatticePoint a p) ^ 2)⁻¹) w :=
        HasDerivAt.fun_sum fun p _ ↦
          (((hasDerivAt_id w).sub_const (Complex.squareLatticePoint a p)).inv
            (sub_ne_zero.mpr (hw p))).congr_deriv (by rw [neg_div, one_div]; rfl)
      rw [hev.deriv_eq, hd_sum.deriv]
  have hz_q : ∀ p : ℤ × ℤ, z + Complex.squareLatticePoint a q ≠ Complex.squareLatticePoint a p :=
    fun p hp ↦ hz (p - q) (by
      rw [eq_sub_of_add_eq hp, Complex.squareLatticePoint_apply, Complex.squareLatticePoint_apply,
        Complex.squareLatticePoint_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring)
  have hdiff_tend : Tendsto (fun N : ℕ ↦
      deriv (logDeriv (WN N)) (z + Complex.squareLatticePoint a q) - deriv (logDeriv (WN N)) z)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let M₀ : ℕ := Nat.ceil (2 * ‖z‖ / a) + 3; let C_b : ℝ := 192 / a ^ 2
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_b / ε); refine ⟨max M₀ (max N₁ 2), fun N hN ↦ ?_⟩
    rw [dist_zero_right, hWN_L2 N hz_q, hWN_L2 N hz]
    let B_N := Complex.latticeBox N; let A_N := B_N.image (· - q)
    let g : ℤ × ℤ → ℂ := fun p ↦ -((z - Complex.squareLatticePoint a p) ^ 2)⁻¹
    have hshift : ∑ p ∈ B_N, -((z + Complex.squareLatticePoint a q -
          Complex.squareLatticePoint a p) ^ 2)⁻¹ = ∑ p ∈ A_N, g p := by
      rw [Finset.sum_image (fun p₁ _ p₂ _ h ↦ sub_left_inj.mp h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsub : Complex.squareLatticePoint a (p - q) =
          Complex.squareLatticePoint a p - Complex.squareLatticePoint a q := by
        simp only [Complex.squareLatticePoint_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
      dsimp only [g]; rw [hsub]; ring_nf
    have h1 := Finset.sum_sdiff_eq_sub (f := g) (Finset.inter_subset_left (s₁ := A_N) (s₂ := B_N))
    have h2 := Finset.sum_sdiff_eq_sub (f := g) (Finset.inter_subset_right (s₁ := A_N) (s₂ := B_N))
    rw [Finset.sdiff_inter_self_left] at h1; rw [Finset.sdiff_inter_self_right] at h2
    rw [hshift, show ∑ p ∈ A_N, g p - ∑ p ∈ B_N, g p =
      ∑ p ∈ A_N \ B_N, g p - ∑ p ∈ B_N \ A_N, g p by rw [h1, h2]; ring]
    have hM₀ : M₀ ≤ N := (le_max_left _ _).trans hN
    have hN2 : 2 ≤ N := (le_max_right N₁ 2).trans ((le_max_right _ _).trans hN)
    have hN_ge : 2 * ‖z‖ / a + 2 ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (2 * ‖z‖ / a)
      have : (Nat.ceil (2 * ‖z‖ / a) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hM₀.trans' (by omega)
      linarith
    have hq_re : q.1.natAbs ≤ 1 := (le_max_left _ _).trans (Complex.latticeLInf_def q ▸ hq)
    have hq_im : q.2.natAbs ≤ 1 := (le_max_right _ _).trans (Complex.latticeLInf_def q ▸ hq)
    have hAB_sub : A_N \ B_N ⊆ Complex.latticeBox (N + 1) \ Complex.latticeBox (N - 2) :=
      fun p hp ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_image, Complex.mem_latticeBox_iff,
          Complex.latticeLInf_def, A_N, B_N] at hp ⊢
        rcases hp with ⟨⟨s, hs, rfl⟩, hpB⟩; simp only [Prod.fst_sub, Prod.snd_sub] at hpB ⊢
        constructor <;> omega
    have hBA_sub : B_N \ A_N ⊆ Complex.latticeBox (N + 1) \ Complex.latticeBox (N - 2) :=
      fun p hp ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_image, Complex.mem_latticeBox_iff,
          Complex.latticeLInf_def, A_N, B_N] at hp ⊢
        rcases hp with ⟨hpB, hpA⟩
        have : ¬ (max (p.1 + q.1).natAbs (p.2 + q.2).natAbs ≤ N) :=
          fun h ↦ hpA ⟨p + q, h, by ext <;> simp⟩
        constructor <;> omega
    have hcard_ann : (Complex.latticeBox (N + 1) \ Complex.latticeBox (N - 2)).card ≤ 24 * N := by
      rw [Finset.card_sdiff_of_subset (fun _ hp ↦ by
          simp only [Complex.mem_latticeBox_iff] at hp ⊢; omega),
        Complex.card_latticeBox, Complex.card_latticeBox]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN2; rw [show k + 2 - 2 = k by omega]
      zify [show (2 * k + 1) ^ 2 ≤ (2 * (k + 2 + 1) + 1) ^ 2 by nlinarith]; nlinarith
    have hnorm_sum : ∀ {S : Finset (ℤ × ℤ)},
        S ⊆ Complex.latticeBox (N + 1) \ Complex.latticeBox (N - 2) →
        ‖∑ p ∈ S, g p‖ ≤ 24 * (N : ℝ) * (4 / (a ^ 2 * ((N : ℝ) ^ 2))) := fun {S} hS ↦ by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            exact_mod_cast (Finset.card_le_card hS).trans hcard_ann))
      have hm := hS hp; simp only [Finset.mem_sdiff, Complex.mem_latticeBox_iff] at hm
      have hlinf_ge : (N : ℝ) - 1 ≤ (Complex.latticeLInf p : ℝ) := by
        rw [show (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
        exact_mod_cast (by omega : N - 1 ≤ Complex.latticeLInf p)
      have hlam_ge : a * (N : ℝ) / 2 + ‖z‖ ≤ ‖Complex.squareLatticePoint a p‖ := by
        have h1 := Complex.mul_latticeLInf_le_norm_squareLatticePoint ha p
        have h2 : 2 * ‖z‖ + 2 * a ≤ a * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hN_ge ha.le
          have : a * (2 * ‖z‖ / a) = 2 * ‖z‖ := by field_simp [ha.ne']
          linarith
        nlinarith
      have hsub_ge : a * (N : ℝ) / 2 ≤ ‖z - Complex.squareLatticePoint a p‖ := by
        have := norm_sub_norm_le (Complex.squareLatticePoint a p) z; rw [norm_sub_rev] at this
        linarith
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      dsimp only [g]; rw [norm_neg, norm_inv, norm_pow]
      exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hsub_ge 2)).trans_eq
        (by field_simp [ha.ne', hN_pos.ne']; ring)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN_gt : C_b / ε < (N : ℝ) :=
      hN₁.trans_le (by exact_mod_cast (le_max_left N₁ 2).trans ((le_max_right _ _).trans hN))
    calc ‖∑ p ∈ A_N \ B_N, g p - ∑ p ∈ B_N \ A_N, g p‖
        ≤ ‖∑ p ∈ A_N \ B_N, g p‖ + ‖∑ p ∈ B_N \ A_N, g p‖ := norm_sub_le _ _
      _ ≤ 24 * (N : ℝ) * (4 / (a ^ 2 * ((N : ℝ) ^ 2))) +
            24 * (N : ℝ) * (4 / (a ^ 2 * ((N : ℝ) ^ 2))) :=
          add_le_add (hnorm_sum hAB_sub) (hnorm_sum hBA_sub)
      _ = C_b / (N : ℝ) := by dsimp only [C_b]; field_simp [ha.ne', hN_pos.ne']; ring
      _ < ε := (div_lt_iff₀ hN_pos).mpr (by have := (div_lt_iff₀ hε).mp hN_gt; linarith)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hL2_tend hz_q).sub (hL2_tend hz)) hdiff_tend)

private lemma weierstrassSquareLimit_eq_div_deriv_sigma {a : ℝ} (ha : 0 < a) (z : ℂ) :
    weierstrassSquareLimit a z =
      Complex.squareLatticeSigma a z / deriv (Complex.squareLatticeSigma a) 0 := by
  let σ := Complex.squareLatticeSigma a; let W := weierstrassSquareLimit a
  have hσ_diff : Differentiable ℂ σ := Complex.differentiable_squareLatticeSigma a
  have hW_diff : Differentiable ℂ W := differentiable_weierstrassSquareLimit ha
  have han_σ : ∀ w, AnalyticAt ℂ σ w := fun w ↦
    hσ_diff.differentiableOn.analyticOnNhd isOpen_univ w (mem_univ w)
  have han_W : ∀ w, AnalyticAt ℂ W w := fun w ↦
    hW_diff.differentiableOn.analyticOnNhd isOpen_univ w (mem_univ w)
  have hord : ∀ w : ℂ, analyticOrderAt σ w = analyticOrderAt W w ∧ analyticOrderAt W w ≠ ⊤ :=
    fun w ↦ by
      by_cases hw : ∃ p : ℤ × ℤ, w = Complex.squareLatticePoint a p
      · obtain ⟨p, rfl⟩ := hw
        have h1 := Complex.analyticOrderAt_squareLatticeSigma_lattice ha p
        have h2 := (han_W _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          (((weierstrassSquareLimit_zeros_and_order ha).1 _).mpr ⟨p, rfl⟩)
          ((weierstrassSquareLimit_zeros_and_order ha).2 p)
        exact ⟨h1.trans h2.symm, by rw [h2]; exact WithTop.coe_ne_top⟩
      · exact ⟨((han_σ w).analyticOrderAt_eq_zero.mpr
            (mt (Complex.squareLatticeSigma_eq_zero_iff ha w).mp hw)).trans
          ((han_W w).analyticOrderAt_eq_zero.mpr
            (mt ((weierstrassSquareLimit_zeros_and_order ha).1 w).mp hw)).symm,
          by rw [(han_W w).analyticOrderAt_eq_zero.mpr
            (mt ((weierstrassSquareLimit_zeros_and_order ha).1 w).mp hw)]; exact WithTop.coe_ne_top⟩
  set H : ℂ → ℂ := toMeromorphicNFOn (σ / W) Set.univ
  have hm : MeromorphicOn (σ / W) Set.univ := fun w _ ↦
    (han_σ w).meromorphicAt.div (han_W w).meromorphicAt
  have hnf : ∀ w : ℂ, MeromorphicNFAt H w := fun w ↦
    meromorphicNFOn_toMeromorphicNFOn (σ / W) _ (mem_univ w)
  have hord0 : ∀ w : ℂ, meromorphicOrderAt H w = 0 := fun w ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hm (mem_univ w),
      meromorphicOrderAt_div (han_σ w).meromorphicAt (han_W w).meromorphicAt,
      (han_σ w).meromorphicOrderAt_eq, (han_W w).meromorphicOrderAt_eq, (hord w).1]
    cases h : analyticOrderAt W w with
    | top => exact absurd h (hord w).2
    | coe n => simp
  have han_H : ∀ w : ℂ, AnalyticAt ℂ H w := fun w ↦
    (hnf w).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hord0 w])
  have hH_diff : Differentiable ℂ H := fun w ↦ (han_H w).differentiableAt
  have hH_ne : ∀ w : ℂ, H w ≠ 0 := fun w ↦ (hnf w).meromorphicOrderAt_eq_zero_iff.mp (hord0 w)
  have hH_eq : ∀ w : ℂ, W w ≠ 0 → H w = σ w / W w := fun w hWw ↦
    tendsto_nhds_unique ((han_H w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((((han_σ w).div (han_W w) hWw).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ w)).symm)
  let U : Set ℂ := {w : ℂ | ∀ p : ℤ × ℤ, w ≠ Complex.squareLatticePoint a p}
  have hU_open : IsOpen U := isOpen_compl_squareLattice ha
  have hW_U : ∀ {u}, u ∈ U → W u ≠ 0 := fun hu ↦
    mt ((weierstrassSquareLimit_zeros_and_order ha).1 _).mp (by push Not; exact hu)
  have hσ_U : ∀ {u}, u ∈ U → σ u ≠ 0 := fun hu ↦
    mt (Complex.squareLatticeSigma_eq_zero_iff ha _).mp (by push Not; exact hu)
  have hH_I : ∀ w : ℂ, H (Complex.I * w) = H w := eq_of_dense_compl ha
    (hH_diff.continuous.comp (continuous_const.mul continuous_id)) hH_diff.continuous fun w hw ↦ by
      have hWIw : W (Complex.I * w) ≠ 0 := by
        change weierstrassSquareLimit a (Complex.I * w) ≠ 0
        rw [weierstrassSquareLimit_I_mul ha w]; exact mul_ne_zero Complex.I_ne_zero (hW_U hw)
      rw [hH_eq _ hWIw, hH_eq w (hW_U hw)]; dsimp only [σ, W]
      rw [squareLatticeSigma_I_mul ha w, weierstrassSquareLimit_I_mul ha w]
      field_simp [Complex.I_ne_zero, hW_U hw]
  let φ : ℂ → ℂ := logDeriv H
  have hφ_diff : Differentiable ℂ φ := fun w ↦
    ((han_H w).deriv.differentiableAt).div (hH_diff w) (hH_ne w)
  have hφ_I : ∀ w : ℂ, φ (Complex.I * w) = -Complex.I * φ w := fun w ↦ by
    have h1 : HasDerivAt (fun x ↦ H (Complex.I * x)) (deriv H (Complex.I * w) * Complex.I) w :=
      (hH_diff _).hasDerivAt.comp w (by simpa using (hasDerivAt_id w).const_mul Complex.I)
    have h2 : deriv H (Complex.I * w) * Complex.I = deriv H w := by
      rw [← h1.deriv, show (fun x ↦ H (Complex.I * x)) = H from funext hH_I]
    dsimp only [φ, logDeriv, Pi.div_apply]; rw [hH_I w, show deriv H (Complex.I * w) =
      -Complex.I * deriv H w by linear_combination Complex.I_sq * deriv H (Complex.I * w) -
        Complex.I * h2]; ring
  have hdφ_I : ∀ w : ℂ, deriv φ (Complex.I * w) = -deriv φ w := fun w ↦ by
    have h1 : HasDerivAt (fun x ↦ φ (Complex.I * x)) (deriv φ (Complex.I * w) * Complex.I) w :=
      (hφ_diff _).hasDerivAt.comp w (by simpa using (hasDerivAt_id w).const_mul Complex.I)
    have heq : deriv φ (Complex.I * w) * Complex.I = -Complex.I * deriv φ w := by
      rw [← h1.deriv, show (fun x ↦ φ (Complex.I * x)) = fun x ↦ -Complex.I * φ x from funext hφ_I,
        ((hφ_diff w).hasDerivAt.const_mul (-Complex.I)).deriv]
    exact mul_right_cancel₀ Complex.I_ne_zero (by linear_combination heq)
  have hdφ_per_of : ∀ (q : ℤ × ℤ) (_ : Complex.latticeLInf q ≤ 1) (αq c_q : ℂ) (_ : c_q ≠ 0)
      (_ : ∀ x : ℂ, σ (x + Complex.squareLatticePoint a q) = c_q * Complex.exp (αq * x) * σ x)
      {w : ℂ}, w ∈ U → deriv φ (w + Complex.squareLatticePoint a q) = deriv φ w := by
    intro q hq αq c_q hc_q hqp w hw
    have hU_shift : ∀ u ∈ U, u + Complex.squareLatticePoint a q ∈ U := fun u hu p hp ↦
      hu (p - q) (by
        rw [eq_sub_of_add_eq hp, Complex.squareLatticePoint_apply,
          Complex.squareLatticePoint_apply, Complex.squareLatticePoint_apply]
        simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring)
    have hd_u : ∀ {u : ℂ}, u ∈ U → deriv φ u = deriv (logDeriv σ) u - deriv (logDeriv W) u :=
      fun {u} hu ↦ by
        have hev : φ =ᶠ[𝓝 u] fun x ↦ logDeriv σ x - logDeriv W x :=
          eventually_of_mem (hU_open.mem_nhds hu) fun x hx ↦ by
            have hevH : H =ᶠ[𝓝 x] σ / W :=
              eventually_of_mem (hU_open.mem_nhds hx) fun y hy ↦ hH_eq y (hW_U hy)
            rw [show φ x = logDeriv H x from rfl, (logDeriv_congr_nhds hevH).eq_of_nhds,
              logDeriv_div x (hσ_U hx) (hW_U hx) (hσ_diff x) (hW_diff x)]
        rw [Filter.EventuallyEq.deriv_eq hev]; exact deriv_fun_sub
          (((han_σ u).deriv.differentiableAt).div (hσ_diff u) (hσ_U hu))
          (((han_W u).deriv.differentiableAt).div (hW_diff u) (hW_U hu))
    have hdσ_per : deriv (logDeriv σ) (w + Complex.squareLatticePoint a q) =
        deriv (logDeriv σ) w := by
      have hd_w : HasDerivAt (fun x ↦ logDeriv σ (x + Complex.squareLatticePoint a q))
          (deriv (logDeriv σ) (w + Complex.squareLatticePoint a q) * 1) w :=
        (((han_σ _).deriv.differentiableAt).div (hσ_diff _)
          (hσ_U (hU_shift w hw))).hasDerivAt.comp w ((hasDerivAt_id w).add_const _)
      have hev_s : (fun x ↦ logDeriv σ (x + Complex.squareLatticePoint a q)) =ᶠ[𝓝 w]
          fun x ↦ logDeriv σ x + αq := eventually_of_mem (hU_open.mem_nhds hw) fun u hu ↦ by
        dsimp only
        have hcomp : logDeriv (fun x ↦ σ (x + Complex.squareLatticePoint a q)) u =
            logDeriv σ (u + Complex.squareLatticePoint a q) := by
          simpa [Function.comp_def] using logDeriv_comp (f := σ)
            (g := fun x ↦ x + Complex.squareLatticePoint a q) (hσ_diff _)
            ((hasDerivAt_id u).add_const _).differentiableAt
        have hexp_d : logDeriv (fun x ↦ Complex.exp (αq * x)) u = αq := by
          have hd : HasDerivAt (fun x ↦ Complex.exp (αq * x)) (Complex.exp (αq * u) * αq) u := by
            simpa using ((hasDerivAt_id u).const_mul αq).cexp
          rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
        rw [← hcomp, show (fun x ↦ σ (x + Complex.squareLatticePoint a q)) =
            fun x ↦ c_q * (Complex.exp (αq * x) * σ x) from funext fun x ↦ by rw [hqp x, mul_assoc],
          logDeriv_const_mul _ _ hc_q, logDeriv_fun_mul (f := fun x ↦ Complex.exp (αq * x))
            (g := σ) u (Complex.exp_ne_zero _) (hσ_U hu) (by fun_prop) (hσ_diff u),
          hexp_d, add_comm]
      simpa using hd_w.deriv.symm.trans
        ((Filter.EventuallyEq.deriv_eq hev_s).trans (deriv_add_const αq))
    rw [hd_u (hU_shift w hw), hd_u hw, hdσ_per,
      deriv_logDeriv_weierstrassSquareLimit_periodic ha q hq hw]
  let D : ℂ → ℂ := deriv φ
  have hD_diff : Differentiable ℂ D := fun w ↦
    ((hφ_diff.differentiableOn.analyticOnNhd isOpen_univ).deriv w (mem_univ w)).differentiableAt
  have hD_per1 : ∀ w : ℂ, D (w + (a : ℂ)) = D w := eq_of_dense_compl ha
    (hD_diff.continuous.comp (continuous_id.add continuous_const)) hD_diff.continuous fun u hu ↦ by
      have hlam : Complex.squareLatticePoint a (1, 0) = (a : ℂ) := by
        rw [Complex.squareLatticePoint_apply]; simp
      rw [← hlam]; refine hdφ_per_of (1, 0) (by rw [Complex.latticeLInf_def]; decide)
        ((Real.pi : ℂ) / (a : ℂ)) (-Complex.exp (Real.pi / 2))
        (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (fun x ↦ ?_) hu
      dsimp only [σ]; rw [hlam, (squareLatticeSigma_shift_basis ha x).1,
        show (Real.pi : ℂ) / 2 + Real.pi * (x / (a : ℂ)) =
          Real.pi / 2 + (Real.pi : ℂ) / (a : ℂ) * x by ring, Complex.exp_add]; ring
  have hD_perI : ∀ w : ℂ, D (w + Complex.I * (a : ℂ)) = D w := eq_of_dense_compl ha
    (hD_diff.continuous.comp (continuous_id.add continuous_const)) hD_diff.continuous fun u hu ↦ by
      have hlam : Complex.squareLatticePoint a (0, 1) = Complex.I * (a : ℂ) := by
        rw [Complex.squareLatticePoint_apply]; simp [mul_comm]
      rw [← hlam]; refine hdφ_per_of (0, 1) (by rw [Complex.latticeLInf_def]; decide)
        (-(Real.pi : ℂ) * Complex.I / (a : ℂ)) (-Complex.exp (Real.pi / 2))
        (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (fun x ↦ ?_) hu
      dsimp only [σ]; rw [hlam, (squareLatticeSigma_shift_basis ha x).2,
        show (Real.pi : ℂ) / 2 - Real.pi * Complex.I * (x / (a : ℂ)) =
          Real.pi / 2 + (-(Real.pi : ℂ) * Complex.I / (a : ℂ) * x) by ring, Complex.exp_add]
      ring
  have hD_int_per : ∀ (p : ℤ × ℤ) (w : ℂ), D (w + Complex.squareLatticePoint a p) = D w := by
    have hshift : ∀ {t : ℂ}, (∀ w, D (w + t) = D w) → ∀ k : ℤ, ∀ w, D (w + (k : ℂ) * t) = D w :=
      fun {t} ht k ↦ Int.induction_on k (fun w ↦ by simp)
        (fun k ih w ↦ by rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, ht, ih])
        fun k ih w ↦ by
          have h1 : (w + (((-k : ℤ) - 1 : ℤ) : ℂ) * t) + t = w + ((-k : ℤ) : ℂ) * t := by
            push_cast; ring
          rw [← ht (w + (((-k : ℤ) - 1 : ℤ) : ℂ) * t), h1, ih]
    intro p w; rw [show w + Complex.squareLatticePoint a p =
      (w + (p.2 : ℂ) * (Complex.I * (a : ℂ))) + (p.1 : ℂ) * (a : ℂ) by
        rw [Complex.squareLatticePoint_apply]; ring, hshift hD_per1, hshift hD_perI]
  let K_box : Set ℂ := {u : ℂ | |u.re| ≤ a / 2 ∧ |u.im| ≤ a / 2}
  have hK_compact : IsCompact K_box := by
    have hbox : K_box = Complex.measurableEquivRealProd ⁻¹'
        (Icc (-(a / 2)) (a / 2) ×ˢ Icc (-(a / 2)) (a / 2)) := by
      ext u; simp only [K_box, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
        abs_le, Complex.measurableEquivRealProd_apply]
    exact hbox ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨u_max, _, hu_max⟩ := hK_compact.exists_isMaxOn ⟨0, by simp [K_box]; linarith [ha]⟩
    hD_diff.continuous.norm.continuousOn
  have hD_bd : Bornology.IsBounded (Set.range D) := isBounded_iff_forall_norm_le.mpr ⟨‖D u_max‖, by
    rintro _ ⟨w, rfl⟩
    have hp := hD_int_per (Complex.nearestSquareLattice a w)
      (w - Complex.squareLatticePoint a (Complex.nearestSquareLattice a w))
    rw [sub_add_cancel] at hp; exact hp ▸ hu_max (Complex.norm_sub_nearestSquareLattice_re_im ha w)⟩
  obtain ⟨C₁, hC₁⟩ := hD_diff.exists_const_forall_eq_of_bounded hD_bd
  have hC₁_0 : C₁ = 0 := by
    have h0 := hdφ_I 0; rw [mul_zero] at h0; change D 0 = -D 0 at h0; rw [hC₁ 0] at h0
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h0)
  have hφ_const := is_const_of_deriv_eq_zero hφ_diff fun w ↦ (hC₁ w).trans hC₁_0
  have hφ_0 : ∀ w : ℂ, φ w = 0 := fun w ↦ by
    have h0 := hφ_I 0; rw [mul_zero] at h0
    have hz0 : φ 0 = 0 := mul_left_cancel₀ (show (1 : ℂ) + Complex.I ≠ 0 by
      intro h; have := congrArg Complex.im h; simp at this) (by linear_combination h0)
    exact (hφ_const w 0).trans hz0
  have hH_const := is_const_of_deriv_eq_zero hH_diff fun w ↦ by
    have h := hφ_0 w; dsimp only [φ, logDeriv, Pi.div_apply] at h
    exact (div_eq_zero_iff.mp h).resolve_right (hH_ne w)
  have hσ_all : ∀ w : ℂ, σ w = H 0 * W w := eq_of_dense_compl ha hσ_diff.continuous
    (continuous_const.mul hW_diff.continuous) fun w hw ↦ by
      have h1 := hH_eq w (hW_U hw); rw [hH_const w 0] at h1
      change H 0 = σ w / W w at h1; rw [eq_div_iff (hW_U hw)] at h1; exact h1.symm
  have hc_eq : deriv σ 0 = H 0 := by
    have hd : HasDerivAt (fun w ↦ H 0 * W w) (H 0 * deriv W 0) 0 :=
      (hW_diff 0).hasDerivAt.const_mul (H 0)
    rw [show σ = fun w ↦ H 0 * W w from funext hσ_all, hd.deriv,
      deriv_weierstrassSquareLimit_zero ha, mul_one]
  dsimp only [σ, W] at hc_eq hσ_all ⊢
  rw [hσ_all z, hc_eq, mul_div_cancel_left₀ _ (hc_eq ▸ deriv_squareLatticeSigma_zero_ne_zero ha)]

/-- Locally uniform convergence on `ℂ` of `weierstrassSquareProdN a N z` to the normalized
Weierstrass sigma function
`Complex.squareLatticeSigma a z / deriv (Complex.squareLatticeSigma a) 0`. -/
theorem tendstoLocallyUniformly_weierstrassSquareProdN {a : ℝ} (ha : 0 < a) :
    TendstoLocallyUniformly (weierstrassSquareProdN a)
      (fun z ↦ Complex.squareLatticeSigma a z / deriv (Complex.squareLatticeSigma a) 0) atTop := by
  have heq : weierstrassSquareLimit a =
      fun z ↦ Complex.squareLatticeSigma a z / deriv (Complex.squareLatticeSigma a) 0 :=
    funext (weierstrassSquareLimit_eq_div_deriv_sigma ha)
  exact heq ▸ tendstoLocallyUniformly_weierstrassSquareLimit ha

/-- Uniform convergence on every compact subset `K ⊆ ℂ` of `weierstrassSquareProdN a N z`. -/
theorem tendstoUniformlyOn_weierstrassSquareProdN {a : ℝ} (ha : 0 < a) {K : Set ℂ}
    (hK : IsCompact K) :
    TendstoUniformlyOn (weierstrassSquareProdN a)
      (fun z ↦ Complex.squareLatticeSigma a z / deriv (Complex.squareLatticeSigma a) 0)
      atTop K :=
  (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (tendstoLocallyUniformly_weierstrassSquareProdN ha)) K hK


end Papers.arxiv_2308_00385
