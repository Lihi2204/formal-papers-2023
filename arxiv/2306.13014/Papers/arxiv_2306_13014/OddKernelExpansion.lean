module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Papers.arxiv_2306_13014.KeyKernelAlgebra

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Odd-`z` Quadratic-Form Step Kernel and Exponential Expansion (`Lemma 4.1`–`Corollary 4.3`)

For an odd prime `p`, nonzero `s ∈ 𝔽_p^×`, and `k : ℕ`, this module constructs the `p^k`-cell
symmetric step kernel `oddQuadKernel p s k` on `(I, volume)` with entry
`cos(2π * q(x + y) / p)` for `q(x) = s ∑_j x_j^2` on `𝔽_p^k`, and proves its signed
edge-incidence exponential expansion (`Lemma 4.1`), quadratic Gauss-sum factorization
(`Fact 4.2`), and rank-`1` isolation bound (`Corollary 4.3`).

## Main declarations

- `oddQuadForm`, `oddQuadForm_def`, `oddQuadForm_add_comm`, `oddQuadForm_neg`,
  `oddQuadKernel`, `oddQuadKernel_mem_Icc`
- `edgeSignWeight`, `edgeSignWeight_def`, `signedIncidenceMatrix`,
  `signedIncidenceMatrix_isSymm`, `signedIncidenceMatrix_apply_of_ne`,
  `edgeSignWeight_of_mem`, `signedIncidenceMatrix_adj_eq_one_or_neg_one`,
  `signedIncidenceMatrix_not_adj_eq_zero`, `sum_edgeFinset_mul_sq_eq_dotProduct`
- `sum_stdAddChar_dotProduct_eq_prod_quadGaussSum`,
  `oddQuadKernel_homDensity_expansion`, `quadGaussSum_eq_legendreSym_mul`,
  `norm_quadGaussSum_div_eq_inv_sqrt`, `one_le_rank_signedIncidenceMatrix`,
  `norm_oddQuadKernel_homDensity_sub_rank_one_le`

## Source correspondence

- `main.tex`:
  - `\label{lem:hom-U-expansion}` -> `oddQuadKernel_homDensity_expansion`
  - `\label{fact:gauss-sum}` -> `quadGaussSum_eq_legendreSym_mul`
  - `\label{cor:hom-rank-expansion}` -> `norm_oddQuadKernel_homDensity_sub_rank_one_le`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits

open scoped ComplexConjugate Matrix Real unitInterval

namespace Papers.arxiv_2306_13014

/-! ### 1. Characteristic-`p` quadratic-form cosine kernel -/

section OddQuadKernel

/-- The diagonal quadratic form `q(x) = s * ∑ j, x j ^ 2` on `𝔽_p^k`. -/
def oddQuadForm (p : ℕ) (s : ZMod p) (k : ℕ) (x : Fin k → ZMod p) : ZMod p :=
  s * ∑ j : Fin k, x j * x j

/-- Definitional formula for `oddQuadForm`. -/
theorem oddQuadForm_def (p : ℕ) (s : ZMod p) (k : ℕ) (x : Fin k → ZMod p) :
    oddQuadForm p s k x = s * ∑ j : Fin k, x j * x j := by
  unfold oddQuadForm
  rfl

/-- Symmetry `q(x + y) = q(y + x)`. -/
theorem oddQuadForm_add_comm (p : ℕ) (s : ZMod p) (k : ℕ) (x y : Fin k → ZMod p) :
    oddQuadForm p s k (x + y) = oddQuadForm p s k (y + x) := by
  rw [add_comm]

/-- Evenness `q(-x) = q(x)`. -/
@[simp, grind =]
theorem oddQuadForm_neg (p : ℕ) (s : ZMod p) (k : ℕ) (x : Fin k → ZMod p) :
    oddQuadForm p s k (-x) = oddQuadForm p s k x := by
  simp [oddQuadForm]

/-- The `p^k`-cell step kernel on `(I, volume)` with entry
`cos(2π * oddQuadForm p s k (x + y) / p)`. -/
def oddQuadKernel (p : ℕ) [NeZero p] (s : ZMod p) (k : ℕ) :
    SymmKernel I (volume : Measure I) :=
  finiteStepKernel (Fin k → ZMod p)
    (fun x y ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (x + y)).val : ℝ) / p))
    fun x y ↦ congrArg
      (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
      (add_comm x y)

/-- Definitional formula for `oddQuadKernel`. -/
theorem oddQuadKernel_def (p : ℕ) [NeZero p] (s : ZMod p) (k : ℕ) :
    oddQuadKernel p s k =
      finiteStepKernel (Fin k → ZMod p)
        (fun x y ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (x + y)).val : ℝ) / p))
        fun x y ↦ congrArg
          (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
          (add_comm x y) := by
  unfold oddQuadKernel
  rfl

/-- Pointwise evaluation of `oddQuadKernel`. -/
theorem oddQuadKernel_apply (p : ℕ) [NeZero p] (s : ZMod p) (k : ℕ) (x y : I) :
    oddQuadKernel p s k x y =
      finiteStepKernel (Fin k → ZMod p)
        (fun a b ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (a + b)).val : ℝ) / p))
        (fun a b ↦ congrArg
          (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
          (add_comm a b)) x y := by
  unfold oddQuadKernel
  rfl

/-- `oddQuadKernel p s k` takes values in `[-1, 1]`. -/
theorem oddQuadKernel_mem_Icc (p : ℕ) [NeZero p] (s : ZMod p) (k : ℕ) (x y : I) :
    oddQuadKernel p s k x y ∈ Set.Icc (-1 : ℝ) 1 := by
  refine finiteStepKernel_mem_Icc _ _ _ (fun a b ↦ ?_) x y
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

end OddQuadKernel

/-! ### 2. Signed edge-incidence matrices and exponential expansion (`Lemma 4.1`) -/

section HomExpansion

/-- Signed edge weight `±1 ∈ ZMod p` for `sgn : G.edgeFinset → Bool`, extended by `0` off
`G.edgeFinset`. -/
def edgeSignWeight {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) (e : Sym2 W) : ZMod p :=
  if h : e ∈ G.edgeFinset then (if sgn ⟨e, h⟩ then 1 else -1) else 0

/-- Definitional formula for `edgeSignWeight`. -/
theorem edgeSignWeight_def {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) (e : Sym2 W) :
    edgeSignWeight G p sgn e =
      if h : e ∈ G.edgeFinset then (if sgn ⟨e, h⟩ then 1 else -1) else 0 := by
  unfold edgeSignWeight
  rfl

/-- The signed edge-incidence matrix `M_G^sgn = ∑_{e ∈ E(G)} sgn_e E_e` over `ZMod p`. -/
def signedIncidenceMatrix {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) : Matrix W W (ZMod p) :=
  Matrix.of fun u v ↦ ∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then edgeSignWeight G p sgn e else 0

/-- Definitional formula for `signedIncidenceMatrix`. -/
theorem signedIncidenceMatrix_def {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) :
    signedIncidenceMatrix G p sgn =
      Matrix.of fun u v ↦ ∑ e ∈ G.edgeFinset,
        if u ∈ e ∧ v ∈ e then edgeSignWeight G p sgn e else 0 := by
  unfold signedIncidenceMatrix
  rfl

/-- Entrywise evaluation of `signedIncidenceMatrix`. -/
theorem signedIncidenceMatrix_apply {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) (u v : W) :
    signedIncidenceMatrix G p sgn u v =
      ∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then edgeSignWeight G p sgn e else 0 := by
  unfold signedIncidenceMatrix
  rfl

/-- `signedIncidenceMatrix G p sgn` is symmetric. -/
theorem signedIncidenceMatrix_isSymm {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) :
    (signedIncidenceMatrix G p sgn).IsSymm := by
  ext u v
  dsimp [signedIncidenceMatrix]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [and_comm]

/-- Off the diagonal (`u ≠ v`), `(signedIncidenceMatrix G p sgn) u v` equals `edgeSignWeight` on
`s(u, v)` if `G.Adj u v`, and `0` otherwise. -/
theorem signedIncidenceMatrix_apply_of_ne {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool)
    {u v : W} (huv : u ≠ v) :
    signedIncidenceMatrix G p sgn u v = edgeSignWeight G p sgn s(u, v) := by
  dsimp [signedIncidenceMatrix]
  have hfilt : (∑ e ∈ G.edgeFinset, if u ∈ e ∧ v ∈ e then edgeSignWeight G p sgn e else 0) =
      ∑ e ∈ G.edgeFinset, if e = s(u, v) then edgeSignWeight G p sgn e else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heff : (u ∈ e ∧ v ∈ e) ↔ e = s(u, v) := by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact (huv rfl).elim
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact (huv rfl).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    simp only [heff]
  rw [hfilt, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [edgeSignWeight, h]

/-- Value of `edgeSignWeight` on an edge of `G`. -/
theorem edgeSignWeight_of_mem {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool) {e : Sym2 W}
    (he : e ∈ G.edgeFinset) :
    edgeSignWeight G p sgn e = if sgn ⟨e, he⟩ then 1 else -1 := by
  simp [edgeSignWeight, he]

/-- For `u ≠ v` with `G.Adj u v`, `(signedIncidenceMatrix G p sgn) u v` is `1` or `-1`. -/
theorem signedIncidenceMatrix_adj_eq_one_or_neg_one {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool)
    {u v : W} (hadj : G.Adj u v) :
    signedIncidenceMatrix G p sgn u v = 1 ∨ signedIncidenceMatrix G p sgn u v = -1 := by
  rw [signedIncidenceMatrix_apply_of_ne G p sgn (G.ne_of_adj hadj)]
  have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  rw [edgeSignWeight_of_mem G p sgn hmem]
  cases sgn ⟨s(u, v), hmem⟩ <;> simp

/-- For `u ≠ v` with `¬ G.Adj u v`, `(signedIncidenceMatrix G p sgn) u v = 0`. -/
theorem signedIncidenceMatrix_not_adj_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool)
    {u v : W} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    signedIncidenceMatrix G p sgn u v = 0 := by
  rw [signedIncidenceMatrix_apply_of_ne G p sgn huv]
  have hnmem : s(u, v) ∉ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hnadj
  simp [edgeSignWeight, hnmem]

/-- Evaluating the quadratic form `y ⬝ᵥ signedIncidenceMatrix G p sgn *ᵥ y` via edge sums. -/
theorem sum_edgeFinset_mul_sq_eq_dotProduct {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (sgn : G.edgeFinset → Bool)
    (y : W → ZMod p) :
    (∑ e ∈ G.edgeFinset, edgeSignWeight G p sgn e *
        Sym2.lift ⟨fun a b ↦ (y a + y b) * (y a + y b),
          fun a b ↦ by dsimp only; rw [add_comm (y a) (y b)]⟩ e) =
      y ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ y) := by
  have hbilin := sum_edgeFinset_bilin_eval G (fun a b : ZMod p ↦ a * b)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_add _ _ _)
    (edgeSignWeight G p sgn) y y
  rw [hbilin]
  simp only [dotProduct, Matrix.mulVec, signedIncidenceMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

private theorem prod_add_bool {α R : Type*} [DecidableEq α] [CommSemiring R]
    (S : Finset α) (f : α → Bool → R) :
    (∏ a ∈ S, (f a true + f a false)) =
      ∑ sgn : S → Bool, ∏ a ∈ S.attach, f a.1 (sgn a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have : Unique ((∅ : Finset α) → Bool) :=
      ⟨⟨fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩,
        fun sgn ↦ funext fun x ↦ absurd x.2 (Finset.notMem_empty x.1)⟩
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    let e : (↥(insert a s) → Bool) ≃ Bool × (s → Bool) :=
      { toFun := fun sgn ↦
          (sgn ⟨a, Finset.mem_insert_self a s⟩,
            fun x ↦ sgn ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun p x ↦
          if hx : x.1 = a then p.1
          else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        left_inv := fun sgn ↦ funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          split_ifs with hxa
          · subst hxa; rfl
          · rfl
        right_inv := fun ⟨b, τ⟩ ↦ Prod.ext (by simp) (funext fun ⟨x, hx⟩ ↦ by
          have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [hne]) }
    have hprod_eq (sgn : ↥(insert a s) → Bool) :
        (∏ x ∈ (insert a s).attach, f x.1 (sgn x)) =
          f a (sgn ⟨a, Finset.mem_insert_self a s⟩) *
            ∏ x ∈ s.attach, f x.1 (sgn ⟨x.1, Finset.mem_insert_of_mem x.2⟩) := by
      rw [Finset.attach_insert, Finset.prod_insert]
      · congr 1
        rw [Finset.prod_image]
        intro x _ y _ h
        exact Subtype.ext (by simpa using h)
      · simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.mk.injEq]
        rintro ⟨⟨x, hx⟩, hxa⟩
        exact ha (hxa ▸ hx)
    have hsum_eq :
        (∑ sgn : ↥(insert a s) → Bool, ∏ x ∈ (insert a s).attach, f x.1 (sgn x)) =
          ∑ p : Bool × (s → Bool), f a p.1 * ∏ x ∈ s.attach, f x.1 (p.2 x) :=
      Fintype.sum_equiv e _ _ fun sgn ↦ hprod_eq sgn
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool, add_mul, Finset.mul_sum, Finset.mul_sum]

private theorem complex_cos_zmod_eq {p : ℕ} [NeZero p] (t : ZMod p) :
    ((Real.cos (2 * Real.pi * (t.val : ℝ) / p) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (ZMod.stdAddChar t + ZMod.stdAddChar (-t)) := by
  have hpos : ZMod.stdAddChar t =
      Complex.exp (((2 * Real.pi * (t.val : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Int.cast_natCast t.val, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have hneg : ZMod.stdAddChar (-t) =
      Complex.exp (-(((2 * Real.pi * (t.val : ℝ) / p : ℝ) : ℂ) * Complex.I)) := by
    have hcast : -t = ((-(t.val : ℤ) : ℤ) : ZMod p) := by simp
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [hpos, hneg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private theorem congr_quad_form {K W : Type*} [CommRing K] [Fintype W] [DecidableEq W]
    (M C : Matrix W W K) (d : W → K) (hdiag : Cᵀ * M * C = Matrix.diagonal d) (z : W → K) :
    (C *ᵥ z) ⬝ᵥ (M *ᵥ (C *ᵥ z)) = ∑ w : W, d w * (z w * z w) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hdiag]
  simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm]

private theorem stdAddChar_sum {ι : Type*} {p : ℕ} [NeZero p] (S : Finset ι)
    (f : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **Single-`sgn` Gauss-sum factorization**: for any symmetric matrix `M` over `𝔽_p` (`p` prime)
congruent via `IsUnit C` to `Matrix.diagonal d`, the exponential sum of `s * (y ⬝ᵥ M *ᵥ y)`
normalized by `p ^ |W|` equals the product of normalized quadratic Gauss sums over the nonzero
entries of `d`. -/
theorem sum_stdAddChar_dotProduct_eq_prod_quadGaussSum {W : Type*} [Fintype W] [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {s : ZMod p} {M C : Matrix W W (ZMod p)} {d : W → ZMod p}
    (hC : IsUnit C) (hdiag : Cᵀ * M * C = Matrix.diagonal d) :
    ((p : ℂ) ^ Fintype.card W)⁻¹ *
        ∑ y : W → ZMod p, ZMod.stdAddChar (s * (y ⬝ᵥ (M *ᵥ y))) =
      ∏ w ∈ Finset.univ.filter (fun w : W ↦ d w ≠ 0),
        (ZMod.quadGaussSum ((d w * s).val : ℤ) p : ℂ) / p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  obtain ⟨U, rfl⟩ := hC
  let e : (W → ZMod p) ≃ (W → ZMod p) :=
    { toFun := ((U : Matrix W W (ZMod p)) *ᵥ ·)
      invFun := ((U⁻¹ : Matrix W W (ZMod p)) *ᵥ ·)
      left_inv := fun z ↦ by dsimp only; rw [Matrix.mulVec_mulVec]; simp
      right_inv := fun z ↦ by dsimp only; rw [Matrix.mulVec_mulVec]; simp }
  have hsum_eq :
      (∑ y : W → ZMod p, ZMod.stdAddChar (s * (y ⬝ᵥ (M *ᵥ y)))) =
        ∑ z : W → ZMod p, ∏ w : W, ZMod.stdAddChar ((d w * s) * z w ^ 2) := by
    refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
    have hy : y = (U : Matrix W W (ZMod p)) *ᵥ (e.symm y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [hy, congr_quad_form M (U : Matrix W W (ZMod p)) d hdiag, Finset.mul_sum]
    rw [stdAddChar_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1
    ring
  rw [hsum_eq, ← Fintype.prod_sum fun w t ↦ ZMod.stdAddChar ((d w * s) * t ^ 2)]
  have h1d (w : W) :
      (∑ t : ZMod p, ZMod.stdAddChar ((d w * s) * t ^ 2)) =
        if d w ≠ 0 then ZMod.quadGaussSum ((d w * s).val : ℤ) p else (p : ℂ) := by
    split_ifs with hdw
    · rw [ZMod.quadGaussSum_eq_sum_stdAddChar]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    · push Not at hdw
      simp [hdw, ZMod.card]
  simp_rw [h1d]
  rw [Finset.prod_ite, Finset.prod_const]
  have hcard : Fintype.card W =
      (Finset.univ.filter fun w : W ↦ d w ≠ 0).card +
        (Finset.univ.filter fun w : W ↦ ¬ d w ≠ 0).card := by
    rw [← Finset.card_univ, Finset.card_filter_add_card_filter_not]
  let S₁ := Finset.univ.filter fun w : W ↦ d w ≠ 0
  let S₀ := Finset.univ.filter fun w : W ↦ ¬ d w ≠ 0
  have hpb : (p : ℂ) ^ S₀.card ≠ 0 := pow_ne_zero _ hp_ne
  calc ((p : ℂ) ^ Fintype.card W)⁻¹ *
        ((∏ x ∈ S₁, ZMod.quadGaussSum ((d x * s).val : ℤ) p) * (p : ℂ) ^ S₀.card)
      = ((p : ℂ) ^ S₁.card)⁻¹ * (∏ x ∈ S₁, ZMod.quadGaussSum ((d x * s).val : ℤ) p) *
          (((p : ℂ) ^ S₀.card)⁻¹ * (p : ℂ) ^ S₀.card) := by
        rw [hcard, pow_add]; ring
    _ = ((p : ℂ) ^ S₁.card)⁻¹ * (∏ x ∈ S₁, ZMod.quadGaussSum ((d x * s).val : ℤ) p) := by
        rw [inv_mul_cancel₀ hpb, mul_one]
    _ = ∏ w ∈ S₁, (ZMod.quadGaussSum ((d w * s).val : ℤ) p : ℂ) / p := by
        rw [Finset.prod_div_distrib, Finset.prod_const, div_eq_mul_inv, mul_comm]

private theorem oddQuadKernel_cos_prod {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) [Fact p.Prime] (s : ZMod p) (k : ℕ)
    (x : W → Fin k → ZMod p) :
    (∏ e ∈ G.edgeFinset,
        ((sym2Eval
          (fun a b ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (a + b)).val : ℝ) / p))
          (fun a b ↦ congrArg
            (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
            (add_comm a b)) x e : ℝ) : ℂ)) =
      ((2 : ℂ) ^ G.edgeFinset.card)⁻¹ *
        ∑ sgn : G.edgeFinset → Bool,
          ∏ e ∈ G.edgeFinset.attach,
            ZMod.stdAddChar
              ((if sgn e then (1 : ZMod p) else -1) *
                Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
                  fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e.1) := by
  have hfactor :
      (∏ e ∈ G.edgeFinset,
          ((sym2Eval
            (fun a b ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (a + b)).val : ℝ) / p))
            (fun a b ↦ congrArg
              (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
              (add_comm a b)) x e : ℝ) : ℂ)) =
        ∏ e ∈ G.edgeFinset,
          ((1 / 2 : ℂ) * (ZMod.stdAddChar (Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
              fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e) +
            ZMod.stdAddChar (-(Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
              fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e)))) := by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      simp only [sym2Eval_mk, Sym2.lift_mk]
      exact complex_cos_zmod_eq _
  rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, one_div, ← inv_pow]
  congr 1
  have hpm (a : ZMod p) :
      ZMod.stdAddChar a + ZMod.stdAddChar (-a) =
        ZMod.stdAddChar ((if true then (1 : ZMod p) else -1) * a) +
          ZMod.stdAddChar ((if false then (1 : ZMod p) else -1) * a) := by
    simp
  simp_rw [hpm]
  exact prod_add_bool G.edgeFinset fun e b ↦
    ZMod.stdAddChar ((if b then (1 : ZMod p) else -1) *
      Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
        fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e)

private theorem oddQuadKernel_sgn_term {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) [Fact p.Prime] (s : ZMod p) (k : ℕ)
    (sgn : G.edgeFinset → Bool) (x : W → Fin k → ZMod p) :
    (∏ e ∈ G.edgeFinset.attach,
        ZMod.stdAddChar
          ((if sgn e then (1 : ZMod p) else -1) *
            Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
              fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e.1)) =
      ∏ j : Fin k, ZMod.stdAddChar
        (s * ((fun w ↦ x w j) ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ fun w ↦ x w j))) := by
  rw [← stdAddChar_sum, ← stdAddChar_sum]
  congr 1
  have hattach :
      (∑ e ∈ G.edgeFinset.attach,
          (if sgn e then (1 : ZMod p) else -1) *
            Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
              fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e.1) =
        ∑ e ∈ G.edgeFinset, edgeSignWeight G p sgn e *
          Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
            fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e := by
    rw [← Finset.sum_attach G.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [edgeSignWeight, e.2]
  rw [hattach]
  have hcoord :
      (∑ e ∈ G.edgeFinset, edgeSignWeight G p sgn e *
          Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
            fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e) =
        ∑ j : Fin k, s * ∑ e ∈ G.edgeFinset, edgeSignWeight G p sgn e *
          Sym2.lift ⟨fun a b ↦ (x a j + x b j) * (x a j + x b j),
            fun a b ↦ by dsimp only; rw [add_comm (x a j) (x b j)]⟩ e := by
    have hswap :
        (∑ e ∈ G.edgeFinset, edgeSignWeight G p sgn e *
            Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
              fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e) =
          ∑ e ∈ G.edgeFinset, ∑ j : Fin k, s * (edgeSignWeight G p sgn e *
            Sym2.lift ⟨fun a b ↦ (x a j + x b j) * (x a j + x b j),
              fun a b ↦ by dsimp only; rw [add_comm (x a j) (x b j)]⟩ e) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, oddQuadForm, Pi.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hcoord]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_edgeFinset_mul_sq_eq_dotProduct]

/-- For any finite graph `G` on `W`, prime `p`, `s ∈ ZMod p`, `k : ℕ`, and any congruence family
`C sgn` with `(C sgn)ᵀ * signedIncidenceMatrix G p sgn * C sgn = Matrix.diagonal (d sgn)` and
`IsUnit (C sgn)`, `2 ^ #G.edgeFinset * t(G, oddQuadKernel p s k)` equals the sum over
`sgn : G.edgeFinset → Bool` of `∏_{d sgn w ≠ 0} (g(d sgn w * s; p) / p) ^ k`. -/
theorem oddQuadKernel_homDensity_expansion {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) [Fact p.Prime] (s : ZMod p) (k : ℕ)
    (C : (G.edgeFinset → Bool) → Matrix W W (ZMod p)) (d : (G.edgeFinset → Bool) → W → ZMod p)
    (hC : ∀ sgn, IsUnit (C sgn))
    (hdiag : ∀ sgn, (C sgn)ᵀ * signedIncidenceMatrix G p sgn * C sgn = Matrix.diagonal (d sgn)) :
    (2 : ℂ) ^ G.edgeFinset.card * (kernelHomDensity G (oddQuadKernel p s k) : ℂ) =
      ∑ sgn : G.edgeFinset → Bool,
        ∏ w ∈ Finset.univ.filter (fun w : W ↦ d sgn w ≠ 0),
          ((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k := by
  have hdens := kernelHomDensity_finiteStepKernel G
    (fun x y ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k (x + y)).val : ℝ) / p))
    (fun x y ↦ congrArg
      (fun v ↦ Real.cos (2 * Real.pi * ((oddQuadForm p s k v).val : ℝ) / p))
      (add_comm x y))
  change kernelHomDensity G (oddQuadKernel p s k) = _ at hdens
  have hcardV : Fintype.card (Fin k → ZMod p) = p ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hdens, hcardV]
  push_cast
  simp_rw [oddQuadKernel_cos_prod G p s k]
  rw [← Finset.mul_sum]
  have h2e : (2 : ℂ) ^ G.edgeFinset.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcancel :
      (2 : ℂ) ^ G.edgeFinset.card *
          ((((p : ℂ) ^ k) ^ Fintype.card W)⁻¹ *
            (((2 : ℂ) ^ G.edgeFinset.card)⁻¹ *
              ∑ x : W → Fin k → ZMod p, ∑ sgn : G.edgeFinset → Bool,
                ∏ e ∈ G.edgeFinset.attach,
                  ZMod.stdAddChar
                    ((if sgn e then (1 : ZMod p) else -1) *
                      Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
                        fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e.1))) =
        (((p : ℂ) ^ k) ^ Fintype.card W)⁻¹ *
          ∑ sgn : G.edgeFinset → Bool, ∑ x : W → Fin k → ZMod p,
            ∏ e ∈ G.edgeFinset.attach,
              ZMod.stdAddChar
                ((if sgn e then (1 : ZMod p) else -1) *
                  Sym2.lift ⟨fun a b ↦ oddQuadForm p s k (x a + x b),
                    fun a b ↦ by dsimp only; rw [add_comm (x a) (x b)]⟩ e.1) := by
    rw [Finset.sum_comm, mul_left_comm ((2 : ℂ) ^ G.edgeFinset.card)
      (((p : ℂ) ^ k) ^ Fintype.card W)⁻¹ _,
      ← mul_assoc ((2 : ℂ) ^ G.edgeFinset.card) ((2 : ℂ) ^ G.edgeFinset.card)⁻¹,
      mul_inv_cancel₀ h2e, one_mul]
  rw [hcancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sgn _ ↦ ?_
  simp_rw [oddQuadKernel_sgn_term G p s k sgn]
  have hpi :
      (∑ x : W → Fin k → ZMod p,
          ∏ j : Fin k, ZMod.stdAddChar
            (s * ((fun w ↦ x w j) ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ fun w ↦ x w j)))) =
        (∑ y : W → ZMod p, ZMod.stdAddChar (s * (y ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ y)))) ^
          k := by
    let e : (W → Fin k → ZMod p) ≃ (Fin k → W → ZMod p) :=
      ⟨fun x j w ↦ x w j, fun x w j ↦ x j w, fun _ ↦ rfl, fun _ ↦ rfl⟩
    calc (∑ x : W → Fin k → ZMod p,
            ∏ j : Fin k, ZMod.stdAddChar
              (s * ((fun w ↦ x w j) ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ fun w ↦ x w j))))
        = ∑ x : Fin k → W → ZMod p,
            ∏ j : Fin k, ZMod.stdAddChar (s * (x j ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ x j))) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∏ _j : Fin k,
            ∑ y : W → ZMod p, ZMod.stdAddChar (s * (y ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ y))) :=
          (Fintype.prod_sum fun (_ : Fin k) y ↦
            ZMod.stdAddChar (s * (y ⬝ᵥ (signedIncidenceMatrix G p sgn *ᵥ y)))).symm
      _ = _ := by simp [Finset.prod_const]
  rw [hpi, pow_right_comm (p : ℂ) k (Fintype.card W), ← inv_pow, ← mul_pow,
    sum_stdAddChar_dotProduct_eq_prod_quadGaussSum (hC sgn) (hdiag sgn), Finset.prod_pow]

/-- For an odd prime `p` and `(μ : ZMod p) ≠ 0`, `quadGaussSum μ p = (legendreSym p μ) *
quadGaussSum 1 p`, where `quadGaussSum 1 p` equals `√p` when `p % 4 = 1` and `I * √p` when
`p % 4 = 3`. -/
theorem quadGaussSum_eq_legendreSym_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {μ : ℤ}
    (hμ : (μ : ZMod p) ≠ 0) :
    ZMod.quadGaussSum μ p = (legendreSym p μ : ℂ) * ZMod.quadGaussSum 1 p ∧
      (p % 4 = 1 → ZMod.quadGaussSum 1 p = (Real.sqrt p : ℂ)) ∧
      (p % 4 = 3 → ZMod.quadGaussSum 1 p = Complex.I * (Real.sqrt p : ℂ)) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  refine ⟨?_, fun h1 ↦ ?_, fun h3 ↦ ?_⟩
  · rw [ZMod.quadGaussSum_prime hp hμ, ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd, mul_assoc]
  · rw [ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd,
      show (p - 1) / 2 % 2 = 0 by omega, pow_zero, one_mul]
  · rw [ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd,
      show (p - 1) / 2 % 2 = 1 by omega, pow_one]

/-- Norm of `quadGaussSum a p / p` for any odd prime `p` and `(a : ZMod p) ≠ 0`. -/
theorem norm_quadGaussSum_div_eq_inv_sqrt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) :
    ‖(ZMod.quadGaussSum (a.val : ℤ) p : ℂ) / p‖ = (Real.sqrt p)⁻¹ := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_odd.pos
  have hgcd : (a.val : ℤ).gcd p = 1 := by
    rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
      ha (by rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]; exact hdvd))
  have hconj := ZMod.conj_mul_quadGaussSum_of_odd hp_odd hgcd
  have hnorm_sq_c : ((‖ZMod.quadGaussSum (a.val : ℤ) p‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← hconj]
  have hnorm_sq : ‖ZMod.quadGaussSum (a.val : ℤ) p‖ ^ 2 = (p : ℝ) := by
    exact_mod_cast hnorm_sq_c
  have hnorm : ‖ZMod.quadGaussSum (a.val : ℤ) p‖ = Real.sqrt p :=
    ((Real.sqrt_eq_iff_eq_sq hp_pos.le (norm_nonneg _)).mpr hnorm_sq.symm).symm
  rw [norm_div, hnorm, Complex.norm_natCast]
  have hsqrt_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  calc Real.sqrt p / p
      = Real.sqrt p / (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_pos.le]
    _ = (Real.sqrt p)⁻¹ := by field_simp [hsqrt_ne]

/-- If `G.edgeFinset.Nonempty`, then `1 ≤ (signedIncidenceMatrix G p sgn).rank` for every
prime `p` and every `sgn`. -/
theorem one_le_rank_signedIncidenceMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.edgeFinset.Nonempty) (p : ℕ) [Fact p.Prime]
    (sgn : G.edgeFinset → Bool) :
    1 ≤ (signedIncidenceMatrix G p sgn).rank := by
  obtain ⟨e, he⟩ := hG
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hne : (signedIncidenceMatrix G p sgn) u v ≠ 0 := by
      rcases signedIncidenceMatrix_adj_eq_one_or_neg_one G p sgn hadj with h | h <;> rw [h]
      · exact one_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
    by_contra hrk
    have hrk0 : (signedIncidenceMatrix G p sgn).rank = 0 := by omega
    have hbot : LinearMap.range (signedIncidenceMatrix G p sgn).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrk0
    have hmem : (signedIncidenceMatrix G p sgn).mulVecLin (Pi.single v 1) ∈
        (⊥ : Submodule (ZMod p) (W → ZMod p)) :=
      hbot ▸ LinearMap.mem_range_self _ _
    rw [Submodule.mem_bot] at hmem
    have huv0 : (signedIncidenceMatrix G p sgn *ᵥ Pi.single v 1) u = 0 := congrFun hmem u
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at huv0
    exact hne huv0

/-- For any finite graph `G` with at least one edge, odd prime `p`, nonzero `s ∈ ZMod p`,
`k : ℕ`, and congruence family `(C, d)`, the difference between
`2 ^ #G.edgeFinset * t(G, oddQuadKernel p s k)` and the sum over rank-`1` signs
`Σ₁ = {sgn | rank (M_G^sgn) = 1}` has norm at most `2 ^ #G.edgeFinset * (p : ℝ)⁻¹ ^ k`. -/
theorem norm_oddQuadKernel_homDensity_sub_rank_one_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.edgeFinset.Nonempty) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (s : ZMod p) (hs : s ≠ 0) (k : ℕ)
    (C : (G.edgeFinset → Bool) → Matrix W W (ZMod p)) (d : (G.edgeFinset → Bool) → W → ZMod p)
    (hC : ∀ sgn, IsUnit (C sgn))
    (hdiag : ∀ sgn, (C sgn)ᵀ * signedIncidenceMatrix G p sgn * C sgn = Matrix.diagonal (d sgn)) :
    ‖(2 : ℂ) ^ G.edgeFinset.card * (kernelHomDensity G (oddQuadKernel p s k) : ℂ) -
        ∑ sgn ∈ Finset.univ.filter (fun sgn : G.edgeFinset → Bool ↦
          (signedIncidenceMatrix G p sgn).rank = 1),
          ∏ w ∈ Finset.univ.filter (fun w : W ↦ d sgn w ≠ 0),
            ((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k‖ ≤
      (2 : ℝ) ^ G.edgeFinset.card * (p : ℝ)⁻¹ ^ k := by
  classical
  let term : (G.edgeFinset → Bool) → ℂ := fun sgn ↦
    ∏ w ∈ Finset.univ.filter (fun w : W ↦ d sgn w ≠ 0),
      ((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k
  let rkOther := Finset.univ.filter fun sgn : G.edgeFinset → Bool ↦
    (signedIncidenceMatrix G p sgn).rank ≠ 1
  rw [oddQuadKernel_homDensity_expansion G p s k C d hC hdiag,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun sgn : G.edgeFinset → Bool ↦ (signedIncidenceMatrix G p sgn).rank = 1),
    add_sub_cancel_left]
  have hterm_norm (sgn : G.edgeFinset → Bool) (hsgn : (signedIncidenceMatrix G p sgn).rank ≠ 1) :
      ‖term sgn‖ ≤ (p : ℝ)⁻¹ ^ k := by
    have hge1 : 1 ≤ (signedIncidenceMatrix G p sgn).rank :=
      one_le_rank_signedIncidenceMatrix G hG p sgn
    have hge2 : 2 ≤ (signedIncidenceMatrix G p sgn).rank := by omega
    have hcard : (Finset.univ.filter fun w : W ↦ d sgn w ≠ 0).card =
        (signedIncidenceMatrix G p sgn).rank :=
      rank_eq_card_filter_diag_of_congr (hC sgn) (hdiag sgn)
    have hnorm_eq :
        ‖term sgn‖ = (Real.sqrt p)⁻¹ ^ (k * (signedIncidenceMatrix G p sgn).rank) := by
      dsimp only [term]
      rw [norm_prod]
      have hfac (w : W) (hw : w ∈ Finset.univ.filter fun w : W ↦ d sgn w ≠ 0) :
          ‖((ZMod.quadGaussSum ((d sgn w * s).val : ℤ) p : ℂ) / p) ^ k‖ =
            (Real.sqrt p)⁻¹ ^ k := by
        rw [norm_pow,
          norm_quadGaussSum_div_eq_inv_sqrt hp (mul_ne_zero (Finset.mem_filter.mp hw).2 hs)]
      rw [Finset.prod_congr rfl hfac, Finset.prod_const, hcard, ← pow_mul]
    rw [hnorm_eq]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      simpa using Real.sqrt_le_sqrt hp1
    have hinv_le1 : (Real.sqrt p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge1
    have hinv_sq : (Real.sqrt p)⁻¹ ^ (2 * k) = (p : ℝ)⁻¹ ^ k := by
      rw [pow_mul, inv_pow, Real.sq_sqrt hp_pos.le]
    rw [← hinv_sq]
    exact pow_le_pow_of_le_one (by positivity) hinv_le1 (by nlinarith)
  calc ‖∑ sgn ∈ rkOther, term sgn‖
      ≤ ∑ sgn ∈ rkOther, ‖term sgn‖ := norm_sum_le _ _
    _ ≤ ∑ _sgn ∈ rkOther, (p : ℝ)⁻¹ ^ k :=
        Finset.sum_le_sum fun sgn hsgn ↦ hterm_norm sgn (Finset.mem_filter.mp hsgn).2
    _ = (rkOther.card : ℝ) * (p : ℝ)⁻¹ ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ G.edgeFinset.card) * (p : ℝ)⁻¹ ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : rkOther.card ≤ Fintype.card (G.edgeFinset → Bool) :=
          Finset.card_le_univ rkOther
        have hcard2 : Fintype.card (G.edgeFinset → Bool) = 2 ^ G.edgeFinset.card := by
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
        exact_mod_cast hle.trans_eq hcard2

end HomExpansion

end Papers.arxiv_2306_13014
