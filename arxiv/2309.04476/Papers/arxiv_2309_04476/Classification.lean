module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Triangles on the Eisenstein Lattice", arXiv:2309.04476 (v1),
   https://arxiv.org/abs/2309.04476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Papers.arxiv_2309_04476.EisensteinLattice

import PaperLib.NumberTheory.Real.Besicovitch
import PaperLib.NumberTheory.Divisor.SquarefreeCore
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Classification of Equable Triangles on the Eisenstein Lattice

This module completes the formalization of Christian Aebi and Grant Cairns, *"Equable Triangles on
the Eisenstein Lattice"* (`arXiv:2309.04476v1`):

* **Rational sums of square roots**: `isSquare_of_sum_sqrt_natCast_eq_ratCast`, proving via
  Besicovitch's linear independence theorem (`Real.linearIndependent_sqrt_of_squarefree`) that if a
  finite sum of real square roots of natural numbers is rational, each radicand is a perfect square.
* **Side-length divisibility (Lemma 1)**: `side_lengths_sqrt_three_mul_nat`, showing
  that any equable triangle with vertices $A = a_1 + a_2\omega$, $B = b_1 + b_2\omega$, $C = 0$
  ($a_1, a_2, b_1, b_2 \in \mathbb{N}$) has side lengths $a, b, c$ each of the form $\sqrt{3}n$
  for $n \in \mathbb{N}_{>0}$.
* **Heron's equation (Equation (1)) and Diophantine classification (Equation (2))**:
  `heron_equable_side_eq`, `equable_eisenstein_half_perimeter_eq`,
  `three_mul_prod_eq_sixteen_mul_sum_even`, and `three_mul_prod_eq_four_mul_sum_solutions`,
  reducing $3uvw = 16(u + v + w)$ to $3xyz = 4(x + y + z)$ and proving that $(1, 2, 6)$ and
  $(2, 2, 2)$ are the unique ordered positive integer solutions, yielding side lengths
  $\{8\sqrt{3}, 7\sqrt{3}, 3\sqrt{3}\}$ and $\{4\sqrt{3}, 4\sqrt{3}, 4\sqrt{3}\}$.
* **Main Theorem (Theorem 1) and Figure 1**: `equableTriangleA`
  ($A = 8 + 4\omega, B = 4 + 8\omega, C = 0$), `equableTriangleB`
  ($A = 6 + 3\omega, B = 8 + 16\omega, C = 0$), verification that both are equable Eisenstein
  triangles, their Cartesian coordinates in Figure 1, their non-congruence
  (`not_areTrianglesCongruent_equableTriangleA_equableTriangleB`), and the complete classification
  `equable_eisenstein_triangle_classification`.

## Main declarations

* `Papers.arxiv_2309_04476.isSquare_of_sum_sqrt_natCast_eq_ratCast`
* `Papers.arxiv_2309_04476.side_lengths_sqrt_three_mul_nat`
* `Papers.arxiv_2309_04476.heron_equable_side_eq`,
  `Papers.arxiv_2309_04476.equable_eisenstein_half_perimeter_eq`,
  `Papers.arxiv_2309_04476.three_mul_prod_eq_four_mul_sum_solutions`
* `Papers.arxiv_2309_04476.equableTriangleA`, `Papers.arxiv_2309_04476.equableTriangleB`,
  `Papers.arxiv_2309_04476.isEquableTriangle_equableTriangleA`,
  `Papers.arxiv_2309_04476.isEquableTriangle_equableTriangleB`,
  `Papers.arxiv_2309_04476.not_areTrianglesCongruent_equableTriangleA_equableTriangleB`,
  `Papers.arxiv_2309_04476.equable_eisenstein_triangle_classification`.

## Source correspondence

* Section 1 (`main.tex`, Theorem 1, lines 46--54):
  `equableTriangleA`, `equableTriangleB`, `equable_eisenstein_triangle_classification`,
  `existsUnique_two_equable_eisenstein_classes`.
* Figure 1 (`main.tex`, lines 58--105):
  `figure1_shifted_equableTriangleA_cartesian`, `figure1_equableTriangleB_cartesian`.
* Section 2 (`main.tex`, Lemma 1, lines 112--121):
  `isSquare_of_sum_sqrt_natCast_eq_ratCast`, `side_lengths_sqrt_three_mul_nat`.
* Section 2 (`main.tex`, Equations (1) and (2), lines 129--171):
  `heron_equable_side_eq`, `equable_eisenstein_half_perimeter_eq`,
  `three_mul_prod_eq_sixteen_mul_sum_even`, `three_mul_prod_eq_four_mul_sum_solutions`.
-/

public section

namespace Papers.arxiv_2309_04476

open scoped EuclideanGeometry

/-! ### 1. Rational Sums of Square Roots and Lemma 1 -/

/-- If a finite sum of real square roots of natural numbers equals a rational number `q`, then
each radicand `m i` is a perfect square in `ℕ`. -/
theorem isSquare_of_sum_sqrt_natCast_eq_ratCast {k : ℕ} (m : Fin k → ℕ) (q : ℚ)
    (hsum : ∑ i : Fin k, Real.sqrt (m i : ℝ) = (q : ℝ)) :
    ∀ i : Fin k, IsSquare (m i) := by
  classical
  let L : Finset ℕ := insert 1 (Finset.univ.image fun i : Fin k ↦ PaperLib.Nat.sqfreeCore (m i))
  have hL_sq : ∀ s : L, Squarefree s.1 := by
    rintro ⟨s, hs⟩
    rcases Finset.mem_insert.mp hs with rfl | hmem
    · exact squarefree_one
    · rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact PaperLib.Nat.squarefree_sqfreeCore (m i)
  have hli : LinearIndependent ℚ (fun s : L ↦ Real.sqrt (s.1 : ℝ)) :=
    Real.linearIndependent_sqrt_of_squarefree Subtype.val_injective hL_sq
  let c : L → ℚ := fun s ↦
    (∑ i : Fin k,
      if PaperLib.Nat.sqfreeCore (m i) = s.1 then (PaperLib.Nat.sqfreeRoot (m i) : ℚ) else 0) -
      if s.1 = 1 then q else 0
  have hcomb : ∑ s : L, c s • Real.sqrt (s.1 : ℝ) = 0 := by
    have hsum_cores :
        ∑ s : L, (∑ i : Fin k,
          if PaperLib.Nat.sqfreeCore (m i) = s.1 then (PaperLib.Nat.sqfreeRoot (m i) : ℝ)
          else 0) * Real.sqrt (s.1 : ℝ) = ∑ i : Fin k, Real.sqrt (m i : ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem : PaperLib.Nat.sqfreeCore (m i) ∈ L :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hite : ∀ s : L,
          (if PaperLib.Nat.sqfreeCore (m i) = s.1 then (PaperLib.Nat.sqfreeRoot (m i) : ℝ)
            else 0) * Real.sqrt (s.1 : ℝ) =
            if s = ⟨PaperLib.Nat.sqfreeCore (m i), hmem⟩ then
              (PaperLib.Nat.sqfreeRoot (m i) : ℝ) * Real.sqrt (PaperLib.Nat.sqfreeCore (m i) : ℝ)
            else 0 := by
        intro s
        by_cases hs : PaperLib.Nat.sqfreeCore (m i) = s.1
        · simp only [hs, ↓reduceIte]
        · have hsub : s ≠ ⟨PaperLib.Nat.sqfreeCore (m i), hmem⟩ :=
            fun h ↦ hs (congrArg Subtype.val h).symm
          simp only [hs, ↓reduceIte, zero_mul]
          simp only [hsub, ↓reduceIte]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore (m i)).symm
    have h1_mem : (1 : ℕ) ∈ L := Finset.mem_insert_self 1 _
    have hq_term : ∑ s : L, (if s.1 = 1 then (q : ℝ) else 0) * Real.sqrt (s.1 : ℝ) = (q : ℝ) := by
      have hite : ∀ s : L,
          (if s.1 = 1 then (q : ℝ) else 0) * Real.sqrt (s.1 : ℝ) =
            if s = ⟨1, h1_mem⟩ then (q : ℝ) else 0 := by
        intro s
        by_cases hs : s.1 = 1
        · have hsub : s = ⟨1, h1_mem⟩ := Subtype.ext hs
          simp only [hs, ↓reduceIte]
          simp only [hsub, ↓reduceIte, Nat.cast_one, Real.sqrt_one, mul_one]
        · have hsub : s ≠ ⟨1, h1_mem⟩ := fun h ↦ hs (congrArg Subtype.val h)
          simp only [hs, ↓reduceIte, zero_mul]
          simp only [hsub, ↓reduceIte]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hexpand : ∑ s : L, c s • Real.sqrt (s.1 : ℝ) =
        (∑ s : L, (∑ i : Fin k,
          if PaperLib.Nat.sqfreeCore (m i) = s.1 then (PaperLib.Nat.sqfreeRoot (m i) : ℝ)
          else 0) * Real.sqrt (s.1 : ℝ)) -
        (∑ s : L, (if s.1 = 1 then (q : ℝ) else 0) * Real.sqrt (s.1 : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [c]
      rw [Rat.smul_def, Rat.cast_sub, sub_mul, Rat.cast_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      · congr 1
        split_ifs <;> simp
    rw [hexpand, hsum_cores, hq_term, hsum, sub_self]
  have hc_zero : ∀ s : L, c s = 0 := Fintype.linearIndependent_iff.mp hli c hcomb
  intro i₀
  by_cases hcore1 : PaperLib.Nat.sqfreeCore (m i₀) = 1
  · refine ⟨PaperLib.Nat.sqfreeRoot (m i₀), ?_⟩
    have hfac := PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore (m i₀)
    rw [hcore1, mul_one, sq] at hfac
    exact hfac.symm
  · have hmem₀ : PaperLib.Nat.sqfreeCore (m i₀) ∈ L :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩)
    have hzero₀ := hc_zero ⟨PaperLib.Nat.sqfreeCore (m i₀), hmem₀⟩
    dsimp [c] at hzero₀
    simp only [hcore1, ↓reduceIte, sub_zero] at hzero₀
    have hsum_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (0 : ℚ) ≤ if PaperLib.Nat.sqfreeCore (m i) = PaperLib.Nat.sqfreeCore (m i₀) then
          (PaperLib.Nat.sqfreeRoot (m i) : ℚ) else 0 := by
      intro i _
      split_ifs <;> positivity
    have hterm₀ := (Finset.sum_eq_zero_iff_of_nonneg hsum_nonneg).mp hzero₀ i₀ (Finset.mem_univ i₀)
    simp only [↓reduceIte] at hterm₀
    have hroot0 : PaperLib.Nat.sqfreeRoot (m i₀) = 0 := Nat.cast_eq_zero.mp hterm₀
    have hm0 : m i₀ = 0 := by
      have hfac := PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore (m i₀)
      rw [hroot0] at hfac
      simpa using hfac.symm
    exact ⟨0, by simp [hm0]⟩

private lemma sqrt_three_mul_eq_of_sq_eq_nat {d : ℝ} (hd_pos : 0 < d) {s : ℕ}
    (hsq : d ^ 2 = (s : ℝ)) (h3s : IsSquare (3 * s)) :
    ∃ n : ℕ, 0 < n ∧ d = Real.sqrt 3 * (n : ℝ) := by
  rcases h3s with ⟨r, hr⟩
  have h3_dvd_sq : 3 ∣ r ^ 2 := ⟨s, by linarith [sq r]⟩
  have h3_dvd_r : 3 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd_sq
  rcases h3_dvd_r with ⟨n, rfl⟩
  have hs_eq : s = 3 * n ^ 2 := by
    have : 3 * s = 3 * (3 * n ^ 2) := by linarith [sq (3 * n)]
    omega
  have hn_pos : 0 < n := by
    by_contra hn0
    push Not at hn0
    have hn_eq0 : n = 0 := Nat.eq_zero_of_le_zero hn0
    rw [hs_eq, hn_eq0] at hsq
    simp at hsq
    linarith
  refine ⟨n, hn_pos, ?_⟩
  have hreal_sq : d ^ 2 = (Real.sqrt 3 * (n : ℝ)) ^ 2 := by
    rw [hsq, hs_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  exact (sq_eq_sq₀ hd_pos.le (by positivity)).mp hreal_sq

/-- **Lemma 1**: For an equable triangle `t` in `ℂ` with vertices
$A = a_1 + a_2\omega$, $B = b_1 + b_2\omega$, and $C = 0$ ($a_1, a_2, b_1, b_2 \in \mathbb{N}$),
each of the three side lengths $a = |AC|$, $b = |BC|$, and $c = |AB|$ is of the form $\sqrt{3}n$
for some positive natural number $n \in \mathbb{N}_{>0}$. -/
theorem side_lengths_sqrt_three_mul_nat (t : Affine.Triangle ℝ ℂ) (a₁ a₂ b₁ b₂ : ℕ)
    (h0 : t.points 0 = (a₁ : ℂ) + (a₂ : ℂ) * eisensteinOmega)
    (h1 : t.points 1 = (b₁ : ℂ) + (b₂ : ℂ) * eisensteinOmega) (h2 : t.points 2 = 0)
    (heq : IsEquableTriangle t) :
    (∃ na : ℕ, 0 < na ∧ dist (t.points 0) (t.points 2) = Real.sqrt 3 * (na : ℝ)) ∧
      (∃ nb : ℕ, 0 < nb ∧ dist (t.points 1) (t.points 2) = Real.sqrt 3 * (nb : ℝ)) ∧
      (∃ nc : ℕ, 0 < nc ∧ dist (t.points 0) (t.points 1) = Real.sqrt 3 * (nc : ℝ)) := by
  have hmem0 : t.points 0 ∈ eisensteinLattice := by
    rw [h0]
    exact eisensteinLattice_nat_add_nat_mul_omega a₁ a₂
  have hmem1 : t.points 1 ∈ eisensteinLattice := by
    rw [h1]
    exact eisensteinLattice_nat_add_nat_mul_omega b₁ b₂
  have hmem2 : t.points 2 ∈ eisensteinLattice := by
    rw [h2]
    exact eisensteinLattice.zero_mem
  obtain ⟨sa, hsa⟩ := dist_sq_mem_eisensteinLattice_isNat hmem0 hmem2
  obtain ⟨sb, hsb⟩ := dist_sq_mem_eisensteinLattice_isNat hmem1 hmem2
  obtain ⟨sc, hsc⟩ := dist_sq_mem_eisensteinLattice_isNat hmem0 hmem1
  have ha_pos : 0 < dist (t.points 0) (t.points 2) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb_pos : 0 < dist (t.points 1) (t.points 2) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc_pos : 0 < dist (t.points 0) (t.points 1) :=
    dist_pos.mpr (t.independent.injective.ne (by decide))
  have hsqrt_a : Real.sqrt ((3 * sa : ℕ) : ℝ) = Real.sqrt 3 * dist (t.points 0) (t.points 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), ← hsa,
      Real.sqrt_sq ha_pos.le]
  have hsqrt_b : Real.sqrt ((3 * sb : ℕ) : ℝ) = Real.sqrt 3 * dist (t.points 1) (t.points 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), ← hsb,
      Real.sqrt_sq hb_pos.le]
  have hsqrt_c : Real.sqrt ((3 * sc : ℕ) : ℝ) = Real.sqrt 3 * dist (t.points 0) (t.points 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), ← hsc,
      Real.sqrt_sq hc_pos.le]
  have hper : dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
      dist (t.points 0) (t.points 1) =
      (Real.sqrt 3 / 4) * |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)| := by
    have hvol := triangle_volume_eisenstein t a₁ a₂ b₁ b₂ h0 h1 h2
    push_cast at hvol
    have heq' := (isEquableTriangle_iff t).mp heq
    rw [trianglePerimeter_def, dist_comm (t.points 2) (t.points 0)] at heq'
    linarith
  let detAbs : ℤ := |(a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁|
  let q : ℚ := (3 / 4 : ℚ) * (detAbs : ℚ)
  have hsum_q : ∑ i : Fin 3, Real.sqrt ((![3 * sa, 3 * sb, 3 * sc] i : ℕ) : ℝ) = (q : ℝ) := by
    have hidx0 : ![3 * sa, 3 * sb, 3 * sc] 0 = 3 * sa := rfl
    have hidx1 : ![3 * sa, 3 * sb, 3 * sc] 1 = 3 * sb := rfl
    have hidx2 : ![3 * sa, 3 * sb, 3 * sc] 2 = 3 * sc := rfl
    rw [Fin.sum_univ_three, hidx0, hidx1, hidx2, hsqrt_a, hsqrt_b, hsqrt_c]
    have hdet_cast : ((detAbs : ℤ) : ℝ) = |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)| := by
      dsimp [detAbs]
      push_cast
      rfl
    dsimp [q]
    push_cast
    rw [hdet_cast]
    calc
      Real.sqrt 3 * dist (t.points 0) (t.points 2) +
          Real.sqrt 3 * dist (t.points 1) (t.points 2) +
          Real.sqrt 3 * dist (t.points 0) (t.points 1)
          = Real.sqrt 3 * (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
              dist (t.points 0) (t.points 1)) := by ring
      _ = Real.sqrt 3 * ((Real.sqrt 3 / 4) * |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)|) := by rw [hper]
      _ = (Real.sqrt 3 * Real.sqrt 3) / 4 * |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)| := by ring
      _ = 3 / 4 * |((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)| := by
            rw [Real.mul_self_sqrt (by norm_num)]
  have hsq_all := isSquare_of_sum_sqrt_natCast_eq_ratCast ![3 * sa, 3 * sb, 3 * sc] q hsum_q
  refine ⟨sqrt_three_mul_eq_of_sq_eq_nat ha_pos hsa (hsq_all 0),
    sqrt_three_mul_eq_of_sq_eq_nat hb_pos hsb (hsq_all 1),
    sqrt_three_mul_eq_of_sq_eq_nat hc_pos hsc (hsq_all 2)⟩

/-! ### 2. Heron's Equable Equation (1) and Diophantine Analysis (2) -/

section HeronEquable

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- **Equation (1)**: For an equable Euclidean triangle `t` with side lengths $a, b, c$,
Heron's formula yields $(a + b + c)(-a + b + c)(a - b + c)(a + b - c) = 16(a + b + c)^2$. -/
theorem heron_equable_side_eq (t : Affine.Triangle ℝ P) (heq : IsEquableTriangle t) :
    (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (-dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (dist (t.points 0) (t.points 2) - dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) *
      (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) -
        dist (t.points 0) (t.points 1)) =
      16 * (dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1)) ^ 2 := by
  have heq' := (isEquableTriangle_iff t).mp heq
  rw [trianglePerimeter_def, dist_comm (t.points 2) (t.points 0)] at heq'
  rw [sixteen_mul_volume_sq_eq_heron, ← heq']
  ring

end HeronEquable

/-- **Equation (2)**: If a non-degenerate triangle `t` with side lengths
$a = \sqrt{3} n_a$, $b = \sqrt{3} n_b$, $c = \sqrt{3} n_c$ ($n_a, n_b, n_c \in \mathbb{N}_{>0}$)
is equable, then $u = n_b + n_c - n_a$, $v = n_a + n_c - n_b$, and $w = n_a + n_b - n_c$ are
strictly positive natural numbers satisfying $3uvw = 16(u + v + w)$. -/
theorem equable_eisenstein_half_perimeter_eq (t : Affine.Triangle ℝ ℂ) (heq : IsEquableTriangle t)
    {na nb nc : ℕ}
    (ha : dist (t.points 0) (t.points 2) = Real.sqrt 3 * (na : ℝ))
    (hb : dist (t.points 1) (t.points 2) = Real.sqrt 3 * (nb : ℝ))
    (hc : dist (t.points 0) (t.points 1) = Real.sqrt 3 * (nc : ℝ)) :
    0 < nb + nc - na ∧ 0 < na + nc - nb ∧ 0 < na + nb - nc ∧
      3 * (nb + nc - na) * (na + nc - nb) * (na + nb - nc) =
        16 * ((nb + nc - na) + (na + nc - nb) + (na + nb - nc)) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hE0 := heron_equable_side_eq t heq
  have hper_pos : 0 < dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
      dist (t.points 0) (t.points 1) := by
    have := dist_pos.mpr (t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    have := dist_nonneg (x := t.points 1) (y := t.points 2)
    have := dist_nonneg (x := t.points 0) (y := t.points 1)
    linarith
  have htri_a : dist (t.points 0) (t.points 2) <
      dist (t.points 0) (t.points 1) + dist (t.points 1) (t.points 2) := by
    refine lt_of_le_of_ne (dist_triangle _ _ _) fun hcol ↦ ?_
    have hzero : -dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1) = 0 := by linarith
    rw [hzero, mul_zero, zero_mul, zero_mul] at hE0
    linarith [sq_pos_of_pos hper_pos]
  have htri_b : dist (t.points 1) (t.points 2) <
      dist (t.points 1) (t.points 0) + dist (t.points 0) (t.points 2) := by
    refine lt_of_le_of_ne (dist_triangle _ _ _) fun hcol ↦ ?_
    rw [dist_comm (t.points 1) (t.points 0)] at hcol
    have hzero : dist (t.points 0) (t.points 2) - dist (t.points 1) (t.points 2) +
        dist (t.points 0) (t.points 1) = 0 := by linarith
    rw [hzero, mul_zero, zero_mul] at hE0
    linarith [sq_pos_of_pos hper_pos]
  have htri_c : dist (t.points 0) (t.points 1) <
      dist (t.points 0) (t.points 2) + dist (t.points 2) (t.points 1) := by
    refine lt_of_le_of_ne (dist_triangle _ _ _) fun hcol ↦ ?_
    rw [dist_comm (t.points 2) (t.points 1)] at hcol
    have hzero : dist (t.points 0) (t.points 2) + dist (t.points 1) (t.points 2) -
        dist (t.points 0) (t.points 1) = 0 := by linarith
    rw [hzero, mul_zero] at hE0
    linarith [sq_pos_of_pos hper_pos]
  rw [dist_comm (t.points 1) (t.points 0)] at htri_b
  rw [dist_comm (t.points 2) (t.points 1)] at htri_c
  rw [ha, hb, hc] at htri_a htri_b htri_c
  have hna_lt : na < nb + nc := by
    have : (na : ℝ) < (nb : ℝ) + (nc : ℝ) := by nlinarith
    exact_mod_cast this
  have hnb_lt : nb < na + nc := by
    have : (nb : ℝ) < (na : ℝ) + (nc : ℝ) := by nlinarith
    exact_mod_cast this
  have hnc_lt : nc < na + nb := by
    have : (nc : ℝ) < (na : ℝ) + (nb : ℝ) := by nlinarith
    exact_mod_cast this
  set u := nb + nc - na
  set v := na + nc - nb
  set w := na + nb - nc
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hw_pos : 0 < w := by omega
  have hu_r : -(Real.sqrt 3 * (na : ℝ)) + Real.sqrt 3 * (nb : ℝ) + Real.sqrt 3 * (nc : ℝ) =
      Real.sqrt 3 * (u : ℝ) := by
    have : (u : ℝ) = (nb : ℝ) + (nc : ℝ) - (na : ℝ) := by
      dsimp [u]
      rw [Nat.cast_sub hna_lt.le, Nat.cast_add]
    rw [this]; ring
  have hv_r : Real.sqrt 3 * (na : ℝ) - Real.sqrt 3 * (nb : ℝ) + Real.sqrt 3 * (nc : ℝ) =
      Real.sqrt 3 * (v : ℝ) := by
    have : (v : ℝ) = (na : ℝ) + (nc : ℝ) - (nb : ℝ) := by
      dsimp [v]
      rw [Nat.cast_sub hnb_lt.le, Nat.cast_add]
    rw [this]; ring
  have hw_r : Real.sqrt 3 * (na : ℝ) + Real.sqrt 3 * (nb : ℝ) - Real.sqrt 3 * (nc : ℝ) =
      Real.sqrt 3 * (w : ℝ) := by
    have : (w : ℝ) = (na : ℝ) + (nb : ℝ) - (nc : ℝ) := by
      dsimp [w]
      rw [Nat.cast_sub hnc_lt.le, Nat.cast_add]
    rw [this]; ring
  have hsum_r : Real.sqrt 3 * (na : ℝ) + Real.sqrt 3 * (nb : ℝ) + Real.sqrt 3 * (nc : ℝ) =
      Real.sqrt 3 * ((u : ℝ) + (v : ℝ) + (w : ℝ)) := by
    linarith
  have hE := heron_equable_side_eq t heq
  rw [ha, hb, hc, hsum_r, hu_r, hv_r, hw_r] at hE
  have hsum_pos : (0 : ℝ) < (u : ℝ) + (v : ℝ) + (w : ℝ) := by positivity
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE_real : 3 * ((u : ℝ) * (v : ℝ) * (w : ℝ)) = 16 * ((u : ℝ) + (v : ℝ) + (w : ℝ)) := by
    have hid1 :
        (Real.sqrt 3 * ((u : ℝ) + (v : ℝ) + (w : ℝ))) * (Real.sqrt 3 * (u : ℝ)) *
          (Real.sqrt 3 * (v : ℝ)) * (Real.sqrt 3 * (w : ℝ)) =
          (Real.sqrt 3 ^ 2) * (Real.sqrt 3 ^ 2) *
            (((u : ℝ) + (v : ℝ) + (w : ℝ)) * ((u : ℝ) * (v : ℝ) * (w : ℝ))) := by ring
    have hid2 :
        16 * (Real.sqrt 3 * ((u : ℝ) + (v : ℝ) + (w : ℝ))) ^ 2 =
          (Real.sqrt 3 ^ 2) * (16 * ((u : ℝ) + (v : ℝ) + (w : ℝ)) ^ 2) := by ring
    rw [hid1, hid2, h3_sq] at hE
    nlinarith
  have hnat : 3 * (u * v * w) = 16 * (u + v + w) := by exact_mod_cast hE_real
  refine ⟨hu_pos, hv_pos, hw_pos, ?_⟩
  linarith

/-- Any natural numbers $u, v, w \in \mathbb{N}$ of the same parity satisfying
$3uvw = 16(u + v + w)$ are all even. -/
theorem three_mul_prod_eq_sixteen_mul_sum_even {u v w : ℕ}
    (huv : Even u ↔ Even v) (hvw : Even v ↔ Even w)
    (h : 3 * u * v * w = 16 * (u + v + w)) :
    Even u ∧ Even v ∧ Even w := by
  have h2_dvd : 2 ∣ (3 * u * v) * w := ⟨8 * (u + v + w), by linarith⟩
  have h_one_even : Even u ∨ Even v ∨ Even w := by
    rw [even_iff_two_dvd, even_iff_two_dvd, even_iff_two_dvd]
    rcases Nat.prime_two.dvd_mul.mp h2_dvd with h3uv | hw
    · rcases Nat.prime_two.dvd_mul.mp h3uv with h3u | hv
      · rcases Nat.prime_two.dvd_mul.mp h3u with h3 | hu
        · omega
        · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hw)
  tauto

/-- Positive integer solutions $0 < x \le y \le z$ of $3xyz = 4(x + y + z)$ are uniquely
$(1, 2, 6)$ and $(2, 2, 2)$. -/
theorem three_mul_prod_eq_four_mul_sum_solutions {x y z : ℕ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : 3 * x * y * z = 4 * (x + y + z)) :
    (x = 1 ∧ y = 2 ∧ z = 6) ∨ (x = 2 ∧ y = 2 ∧ z = 2) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  have hx_le_two : x ≤ 2 := by
    by_contra hx3
    push Not at hx3
    have hy3 : 3 ≤ y := le_trans hx3 hxy
    have hz3 : 3 ≤ z := le_trans hy3 hyz
    have h1 : 3 * x ≤ y * z := by nlinarith
    have h2 : 3 * y ≤ y * z := by nlinarith
    have h3 : 3 * z ≤ y * z := by nlinarith
    have h4 : 9 * (y * z) ≤ (3 * x * y) * z := by nlinarith
    linarith
  rcases (show x = 1 ∨ x = 2 by omega) with rfl | rfl
  · left
    have hy_le_three : y ≤ 3 := by
      by_contra hy4
      push Not at hy4
      have hz4 : 4 ≤ z := le_trans hy4 hyz
      have h1 : 4 ≤ y * z := by nlinarith
      have h2 : 4 * y ≤ y * z := by nlinarith
      have h3 : 4 * z ≤ y * z := by nlinarith
      have h4 : (3 * 1 * y) * z = 3 * (y * z) := by ring
      linarith
    rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl
    · omega
    · refine ⟨rfl, rfl, ?_⟩
      omega
    · omega
  · right
    have hy_le_two : y ≤ 2 := by
      by_contra hy3
      push Not at hy3
      have hz3 : 3 ≤ z := le_trans hy3 hyz
      have h1 : 9 ≤ y * z := by nlinarith
      have h2 : 3 * y ≤ y * z := by nlinarith
      have h3 : 3 * z ≤ y * z := by nlinarith
      have h4 : (3 * 2 * y) * z = 6 * (y * z) := by ring
      linarith
    have hy2 : y = 2 := by omega
    subst hy2
    refine ⟨rfl, rfl, ?_⟩
    omega

/-! ### 3. The Two Concrete Solutions, Figure 1, and Theorem 1 -/

/-- Vertex family `(8 + 4ω, 4 + 8ω, 0)` of the first (equilateral) equable triangle on the
Eisenstein lattice (Theorem 1(a)). -/
noncomputable def equableTriangleAVertices : Fin 3 → ℂ :=
  ![8 + 4 * eisensteinOmega, 4 + 8 * eisensteinOmega, 0]

private lemma affineIndependent_equableTriangleAVertices :
    AffineIndependent ℝ equableTriangleAVertices := by
  rw [affineIndependent_iff_not_collinear]
  intro hcol
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (⟨2, rfl⟩ : (0 : ℂ) ∈ Set.range equableTriangleAVertices)).mp hcol
  obtain ⟨r₀, hr₀⟩ := hv (equableTriangleAVertices 0) ⟨0, rfl⟩
  obtain ⟨r₁, hr₁⟩ := hv (equableTriangleAVertices 1) ⟨1, rfl⟩
  simp only [equableTriangleAVertices, Matrix.cons_val_zero, Matrix.cons_val_one, vadd_eq_add,
    add_zero, Complex.real_smul] at hr₀ hr₁
  have him0 := congrArg Complex.im hr₀
  have him1 := congrArg Complex.im hr₁
  have hre0 := congrArg Complex.re hr₀
  have hre1 := congrArg Complex.re hr₁
  simp only [Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
    eisensteinOmega_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, zero_add]
    at him0 him1
  simp only [Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re,
    eisensteinOmega_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre0 hre1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  nlinarith

/-- The first (equilateral) equable triangle on the Eisenstein lattice with vertices
$A = 8 + 4\omega$, $B = 4 + 8\omega$, $C = 0$ and side lengths $(4\sqrt{3}, 4\sqrt{3}, 4\sqrt{3})$
(Theorem 1(a)). -/
noncomputable def equableTriangleA : Affine.Triangle ℝ ℂ :=
  ⟨equableTriangleAVertices, affineIndependent_equableTriangleAVertices⟩

/-- Every vertex of `equableTriangleA` lies in `eisensteinLattice`. -/
theorem equableTriangleA_mem_eisensteinLattice (i : Fin 3) :
    equableTriangleA.points i ∈ eisensteinLattice := by
  fin_cases i
  · simpa [equableTriangleA, equableTriangleAVertices] using
      eisensteinLattice_nat_add_nat_mul_omega 8 4
  · simpa [equableTriangleA, equableTriangleAVertices] using
      eisensteinLattice_nat_add_nat_mul_omega 4 8
  · simp [equableTriangleA, equableTriangleAVertices]

/-- The three side lengths of `equableTriangleA` are all equal to $4\sqrt{3}$. -/
theorem equableTriangleA_dists :
    dist (equableTriangleA.points 0) (equableTriangleA.points 2) = 4 * Real.sqrt 3 ∧
      dist (equableTriangleA.points 1) (equableTriangleA.points 2) = 4 * Real.sqrt 3 ∧
      dist (equableTriangleA.points 0) (equableTriangleA.points 1) = 4 * Real.sqrt 3 := by
  have hsq : ∀ d : ℝ, 0 ≤ d → d ^ 2 = 48 → d = 4 * Real.sqrt 3 := fun d hd h ↦ by
    refine (sq_eq_sq₀ hd (by positivity)).mp ?_
    rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h02 : dist (equableTriangleA.points 0) (equableTriangleA.points 2) ^ 2 = 48 := by
    have hd := dist_sq_int_add_int_mul_omega 8 4 0 0
    simpa [equableTriangleA, equableTriangleAVertices] using hd
  have h12 : dist (equableTriangleA.points 1) (equableTriangleA.points 2) ^ 2 = 48 := by
    have hd := dist_sq_int_add_int_mul_omega 4 8 0 0
    simpa [equableTriangleA, equableTriangleAVertices] using hd
  have h01 : dist (equableTriangleA.points 0) (equableTriangleA.points 1) ^ 2 = 48 := by
    have hd := dist_sq_int_add_int_mul_omega 8 4 4 8
    simpa [equableTriangleA, equableTriangleAVertices] using hd
  exact ⟨hsq _ dist_nonneg h02, hsq _ dist_nonneg h12, hsq _ dist_nonneg h01⟩

/-- `equableTriangleA` is equable (perimeter and area both equal $12\sqrt{3}$). -/
theorem isEquableTriangle_equableTriangleA : IsEquableTriangle equableTriangleA := by
  rw [isEquableTriangle_iff, trianglePerimeter_def]
  obtain ⟨h02, h12, h01⟩ := equableTriangleA_dists
  have hvol := triangle_signed_volume_eisenstein equableTriangleA 8 4 4 8
    (by simp [equableTriangleA, equableTriangleAVertices])
    (by simp [equableTriangleA, equableTriangleAVertices])
    (by simp [equableTriangleA, equableTriangleAVertices])
    (by norm_num)
  rw [dist_comm (equableTriangleA.points 2) (equableTriangleA.points 0), h01, h12, h02, hvol]
  norm_num
  ring

/-- Vertex family `(6 + 3ω, 8 + 16ω, 0)` of the second equable triangle on the Eisenstein lattice
(Theorem 1(b)). -/
noncomputable def equableTriangleBVertices : Fin 3 → ℂ :=
  ![6 + 3 * eisensteinOmega, 8 + 16 * eisensteinOmega, 0]

private lemma affineIndependent_equableTriangleBVertices :
    AffineIndependent ℝ equableTriangleBVertices := by
  rw [affineIndependent_iff_not_collinear]
  intro hcol
  obtain ⟨v, hv⟩ :=
    (collinear_iff_of_mem (⟨2, rfl⟩ : (0 : ℂ) ∈ Set.range equableTriangleBVertices)).mp hcol
  obtain ⟨r₀, hr₀⟩ := hv (equableTriangleBVertices 0) ⟨0, rfl⟩
  obtain ⟨r₁, hr₁⟩ := hv (equableTriangleBVertices 1) ⟨1, rfl⟩
  simp only [equableTriangleBVertices, Matrix.cons_val_zero, Matrix.cons_val_one, vadd_eq_add,
    add_zero, Complex.real_smul] at hr₀ hr₁
  have him0 := congrArg Complex.im hr₀
  have him1 := congrArg Complex.im hr₁
  have hre0 := congrArg Complex.re hr₀
  have hre1 := congrArg Complex.re hr₁
  simp only [Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
    eisensteinOmega_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, zero_add]
    at him0 him1
  simp only [Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re,
    eisensteinOmega_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre0 hre1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  nlinarith

/-- The second equable triangle on the Eisenstein lattice with vertices $A = 6 + 3\omega$,
$B = 8 + 16\omega$, $C = 0$ and side lengths $(3\sqrt{3}, 8\sqrt{3}, 7\sqrt{3})$
(Theorem 1(b)). -/
noncomputable def equableTriangleB : Affine.Triangle ℝ ℂ :=
  ⟨equableTriangleBVertices, affineIndependent_equableTriangleBVertices⟩

/-- Every vertex of `equableTriangleB` lies in `eisensteinLattice`. -/
theorem equableTriangleB_mem_eisensteinLattice (i : Fin 3) :
    equableTriangleB.points i ∈ eisensteinLattice := by
  fin_cases i
  · simpa [equableTriangleB, equableTriangleBVertices] using
      eisensteinLattice_nat_add_nat_mul_omega 6 3
  · simpa [equableTriangleB, equableTriangleBVertices] using
      eisensteinLattice_nat_add_nat_mul_omega 8 16
  · simp [equableTriangleB, equableTriangleBVertices]

/-- The three side lengths of `equableTriangleB` are $3\sqrt{3}$, $8\sqrt{3}$, and $7\sqrt{3}$. -/
theorem equableTriangleB_dists :
    dist (equableTriangleB.points 0) (equableTriangleB.points 2) = 3 * Real.sqrt 3 ∧
      dist (equableTriangleB.points 1) (equableTriangleB.points 2) = 8 * Real.sqrt 3 ∧
      dist (equableTriangleB.points 0) (equableTriangleB.points 1) = 7 * Real.sqrt 3 := by
  have hsq : ∀ (k : ℝ) (d : ℝ), 0 ≤ k → 0 ≤ d → d ^ 2 = 3 * k ^ 2 → d = k * Real.sqrt 3 :=
    fun k d hk hd h ↦ by
      refine (sq_eq_sq₀ hd (by positivity)).mp ?_
      rw [h, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
  have hpt0 : equableTriangleB.points 0 = ((6 : ℤ) : ℂ) + ((3 : ℤ) : ℂ) * eisensteinOmega := by
    simp [equableTriangleB, equableTriangleBVertices]
  have hpt1 : equableTriangleB.points 1 = ((8 : ℤ) : ℂ) + ((16 : ℤ) : ℂ) * eisensteinOmega := by
    simp [equableTriangleB, equableTriangleBVertices]
  have hpt2 : equableTriangleB.points 2 = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * eisensteinOmega := by
    simp [equableTriangleB, equableTriangleBVertices]
  have h02 : dist (equableTriangleB.points 0) (equableTriangleB.points 2) ^ 2 = 3 * 3 ^ 2 := by
    rw [hpt0, hpt2, dist_sq_int_add_int_mul_omega]
    norm_num
  have h12 : dist (equableTriangleB.points 1) (equableTriangleB.points 2) ^ 2 = 3 * 8 ^ 2 := by
    rw [hpt1, hpt2, dist_sq_int_add_int_mul_omega]
    norm_num
  have h01 : dist (equableTriangleB.points 0) (equableTriangleB.points 1) ^ 2 = 3 * 7 ^ 2 := by
    rw [hpt0, hpt1, dist_sq_int_add_int_mul_omega]
    norm_num
  exact ⟨hsq 3 _ (by norm_num) dist_nonneg h02,
    hsq 8 _ (by norm_num) dist_nonneg h12,
    hsq 7 _ (by norm_num) dist_nonneg h01⟩

/-- `equableTriangleB` is equable (perimeter and area both equal $18\sqrt{3}$). -/
theorem isEquableTriangle_equableTriangleB : IsEquableTriangle equableTriangleB := by
  rw [isEquableTriangle_iff, trianglePerimeter_def]
  obtain ⟨h02, h12, h01⟩ := equableTriangleB_dists
  have hvol := triangle_signed_volume_eisenstein equableTriangleB 6 3 8 16
    (by simp [equableTriangleB, equableTriangleBVertices])
    (by simp [equableTriangleB, equableTriangleBVertices])
    (by simp [equableTriangleB, equableTriangleBVertices])
    (by norm_num)
  rw [dist_comm (equableTriangleB.points 2) (equableTriangleB.points 0), h01, h12, h02, hvol]
  norm_num
  ring

/-- The two canonical equable Eisenstein triangles `equableTriangleA` and `equableTriangleB` are
not congruent under Euclidean motions. -/
theorem not_areTrianglesCongruent_equableTriangleA_equableTriangleB :
    ¬ AreTrianglesCongruent equableTriangleA equableTriangleB := by
  intro hcong
  rcases (areTrianglesCongruent_def equableTriangleA equableTriangleB).mp hcong with ⟨f, σ, hσ⟩
  obtain ⟨ha02, ha12, ha01⟩ := equableTriangleA_dists
  obtain ⟨hb02, hb12, hb01⟩ := equableTriangleB_dists
  have hdist : dist (equableTriangleB.points (σ 0)) (equableTriangleB.points (σ 2)) =
      4 * Real.sqrt 3 := by
    rw [← hσ 0, ← hσ 2, f.dist_map, ha02]
  have hne : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  obtain ⟨i, hi⟩ : ∃ i, σ 0 = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, σ 2 = j := ⟨_, rfl⟩
  rw [hi, hj] at hne hdist
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · change dist (equableTriangleB.points 0) (equableTriangleB.points 1) = _ at hdist
    rw [hb01] at hdist; nlinarith
  · change dist (equableTriangleB.points 0) (equableTriangleB.points 2) = _ at hdist
    rw [hb02] at hdist; nlinarith
  · change dist (equableTriangleB.points 1) (equableTriangleB.points 0) = _ at hdist
    rw [dist_comm, hb01] at hdist; nlinarith
  · exact absurd rfl hne
  · change dist (equableTriangleB.points 1) (equableTriangleB.points 2) = _ at hdist
    rw [hb12] at hdist; nlinarith
  · change dist (equableTriangleB.points 2) (equableTriangleB.points 0) = _ at hdist
    rw [dist_comm, hb02] at hdist; nlinarith
  · change dist (equableTriangleB.points 2) (equableTriangleB.points 1) = _ at hdist
    rw [dist_comm, hb12] at hdist; nlinarith
  · exact absurd rfl hne

/-- **Figure 1 Cartesian coordinates (blue triangle)**: translating `equableTriangleA`
by $5$ places its vertices at $(5, 0)$, $(11, 2\sqrt{3})$, and $(5, 4\sqrt{3})$. -/
theorem figure1_shifted_equableTriangleA_cartesian :
    (equableTriangleA.points 2 + 5 = ⟨5, 0⟩) ∧
      (equableTriangleA.points 0 + 5 = ⟨11, 2 * Real.sqrt 3⟩) ∧
      (equableTriangleA.points 1 + 5 = ⟨5, 4 * Real.sqrt 3⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Complex.ext <;>
    simp [equableTriangleA, equableTriangleAVertices] <;>
    ring

/-- **Figure 1 Cartesian coordinates (red triangle)**: the vertices of
`equableTriangleB` have Cartesian coordinates $(0, 0)$, $(9/2, 3\sqrt{3}/2)$, and $(0, 8\sqrt{3})$.
-/
theorem figure1_equableTriangleB_cartesian :
    (equableTriangleB.points 2 = ⟨0, 0⟩) ∧
      (equableTriangleB.points 0 = ⟨9 / 2, 3 * Real.sqrt 3 / 2⟩) ∧
      (equableTriangleB.points 1 = ⟨0, 8 * Real.sqrt 3⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    apply Complex.ext <;>
    simp [equableTriangleB, equableTriangleBVertices] <;>
    ring

private lemma exists_perm_of_sorted_nat_triple (a b c : ℕ) :
    ∃ (x y z : ℕ) (τ : Equiv.Perm (Fin 3)),
      x ≤ y ∧ y ≤ z ∧ ![x, y, z] = ![a, b, c] ∘ τ := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · refine ⟨a, b, c, 1, hab, hbc, ?_⟩
      ext i; fin_cases i <;> rfl
    · by_cases hac : a ≤ c
      · refine ⟨a, c, b, Equiv.swap 1 2, hac, by omega, ?_⟩
        ext i; fin_cases i <;> rfl
      · refine ⟨c, a, b, Equiv.swap 0 2 * Equiv.swap 1 2, by omega, hab, ?_⟩
        ext i; fin_cases i <;> rfl
  · by_cases hac : a ≤ c
    · refine ⟨b, a, c, Equiv.swap 0 1, by omega, hac, ?_⟩
      ext i; fin_cases i <;> rfl
    · by_cases hbc : b ≤ c
      · refine ⟨b, c, a, Equiv.swap 0 1 * Equiv.swap 1 2, hbc, by omega, ?_⟩
        ext i; fin_cases i <;> rfl
      · refine ⟨c, b, a, Equiv.swap 0 2, by omega, by omega, ?_⟩
        ext i; fin_cases i <;> rfl

private lemma perm_vecCons_cases (x₀ y₀ z₀ : ℕ) (τ : Equiv.Perm (Fin 3)) :
    (![x₀, y₀, z₀] (τ 0) = x₀ ∧ ![x₀, y₀, z₀] (τ 1) = y₀ ∧ ![x₀, y₀, z₀] (τ 2) = z₀) ∨
    (![x₀, y₀, z₀] (τ 0) = x₀ ∧ ![x₀, y₀, z₀] (τ 1) = z₀ ∧ ![x₀, y₀, z₀] (τ 2) = y₀) ∨
    (![x₀, y₀, z₀] (τ 0) = y₀ ∧ ![x₀, y₀, z₀] (τ 1) = x₀ ∧ ![x₀, y₀, z₀] (τ 2) = z₀) ∨
    (![x₀, y₀, z₀] (τ 0) = y₀ ∧ ![x₀, y₀, z₀] (τ 1) = z₀ ∧ ![x₀, y₀, z₀] (τ 2) = x₀) ∨
    (![x₀, y₀, z₀] (τ 0) = z₀ ∧ ![x₀, y₀, z₀] (τ 1) = x₀ ∧ ![x₀, y₀, z₀] (τ 2) = y₀) ∨
    (![x₀, y₀, z₀] (τ 0) = z₀ ∧ ![x₀, y₀, z₀] (τ 1) = y₀ ∧ ![x₀, y₀, z₀] (τ 2) = x₀) := by
  obtain ⟨i0, hi0⟩ : ∃ i0, τ 0 = i0 := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1, τ 1 = i1 := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ i2, τ 2 = i2 := ⟨_, rfl⟩
  have h01 : i0 ≠ i1 := hi0 ▸ hi1 ▸ τ.injective.ne (by decide)
  have h12 : i1 ≠ i2 := hi1 ▸ hi2 ▸ τ.injective.ne (by decide)
  have h02 : i0 ≠ i2 := hi0 ▸ hi2 ▸ τ.injective.ne (by decide)
  rw [hi0, hi1, hi2]
  fin_cases i0 <;> fin_cases i1 <;> fin_cases i2 <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h12
    | exact absurd rfl h02
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

private lemma areTrianglesCongruent_of_perm_dists_eq (t₁ t₂ : Affine.Triangle ℝ ℂ)
    (σ : Equiv.Perm (Fin 3))
    (h02 : dist (t₁.points (σ 0)) (t₁.points (σ 2)) = dist (t₂.points 0) (t₂.points 2))
    (h12 : dist (t₁.points (σ 1)) (t₁.points (σ 2)) = dist (t₂.points 1) (t₂.points 2))
    (h01 : dist (t₁.points (σ 0)) (t₁.points (σ 1)) = dist (t₂.points 0) (t₂.points 1)) :
    AreTrianglesCongruent t₁ t₂ := by
  refine areTrianglesCongruent_symm ?_
  rw [areTrianglesCongruent_iff_exists_perm_dist_eq]
  refine ⟨σ, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · simp only [dist_self]
  · change dist (t₂.points 0) (t₂.points 1) = dist (t₁.points (σ 0)) (t₁.points (σ 1))
    exact h01.symm
  · change dist (t₂.points 0) (t₂.points 2) = dist (t₁.points (σ 0)) (t₁.points (σ 2))
    exact h02.symm
  · change dist (t₂.points 1) (t₂.points 0) = dist (t₁.points (σ 1)) (t₁.points (σ 0))
    rw [dist_comm (t₂.points 1) (t₂.points 0), dist_comm (t₁.points (σ 1)) (t₁.points (σ 0))]
    exact h01.symm
  · simp only [dist_self]
  · change dist (t₂.points 1) (t₂.points 2) = dist (t₁.points (σ 1)) (t₁.points (σ 2))
    exact h12.symm
  · change dist (t₂.points 2) (t₂.points 0) = dist (t₁.points (σ 2)) (t₁.points (σ 0))
    rw [dist_comm (t₂.points 2) (t₂.points 0), dist_comm (t₁.points (σ 2)) (t₁.points (σ 0))]
    exact h02.symm
  · change dist (t₂.points 2) (t₂.points 1) = dist (t₁.points (σ 2)) (t₁.points (σ 1))
    rw [dist_comm (t₂.points 2) (t₂.points 1), dist_comm (t₁.points (σ 2)) (t₁.points (σ 1))]
    exact h12.symm
  · simp only [dist_self]

/-- **Theorem 1**: Up to Euclidean motions (`AreTrianglesCongruent`), there are precisely two
equable triangles having vertices on the Eisenstein lattice:
(a) `equableTriangleA` ($A = 8 + 4\omega, B = 4 + 8\omega, C = 0$), and
(b) `equableTriangleB` ($A = 6 + 3\omega, B = 8 + 16\omega, C = 0$). -/
theorem equable_eisenstein_triangle_classification (t : Affine.Triangle ℝ ℂ)
    (ht : ∀ i : Fin 3, t.points i ∈ eisensteinLattice) :
    IsEquableTriangle t ↔
      AreTrianglesCongruent t equableTriangleA ∨ AreTrianglesCongruent t equableTriangleB := by
  constructor
  · intro heq
    obtain ⟨t', a₁, a₂, b₁, b₂, hcong, h0, h1, h2, _⟩ :=
      exists_congruent_eisenstein_triangle_nonneg_coords t ht
    have heq' : IsEquableTriangle t' := by
      rcases (areTrianglesCongruent_def t t').mp hcong with ⟨f, σ, hσ⟩
      have hmap : t.map f.toAffineMap f.injective = t'.reindex σ⁻¹ := by
        ext i
        have hp1 : (t.map f.toAffineMap f.injective).points i = f (t.points i) := rfl
        have hp2 : (t'.reindex σ⁻¹).points i = t'.points (σ i) := by
          simp only [Affine.Simplex.reindex_points, Function.comp_apply]
          exact congrArg t'.points (DFunLike.congr_fun (Equiv.symm_symm σ) i)
        rw [hp1, hp2, hσ i]
      have heq_map : IsEquableTriangle (t.map f.toAffineMap f.injective) :=
        (isEquableTriangle_map t f.toAffineIsometry).mpr heq
      rw [hmap, isEquableTriangle_reindex] at heq_map
      exact heq_map
    obtain ⟨⟨na, _, hda⟩, ⟨nb, _, hdb⟩, ⟨nc, _, hdc⟩⟩ :=
      side_lengths_sqrt_three_mul_nat t' a₁ a₂ b₁ b₂ h0 h1 h2 heq'
    obtain ⟨hu_pos, hv_pos, hw_pos, hE1⟩ :=
      equable_eisenstein_half_perimeter_eq t' heq' hda hdb hdc
    set u := nb + nc - na
    set v := na + nc - nb
    set w := na + nb - nc
    have huv : Even u ↔ Even v := by
      dsimp [u, v]
      rw [even_iff_two_dvd, even_iff_two_dvd]
      omega
    have hvw : Even v ↔ Even w := by
      dsimp [v, w]
      rw [even_iff_two_dvd, even_iff_two_dvd]
      omega
    obtain ⟨⟨x₀, hu⟩, ⟨y₀, hv⟩, ⟨z₀, hw⟩⟩ :=
      three_mul_prod_eq_sixteen_mul_sum_even huv hvw hE1
    have hx₀_pos : 0 < x₀ := by omega
    have hy₀_pos : 0 < y₀ := by omega
    have hz₀_pos : 0 < z₀ := by omega
    have hxyz₀ : 3 * x₀ * y₀ * z₀ = 4 * (x₀ + y₀ + z₀) := by
      rw [hu, hv, hw] at hE1
      linarith [show 3 * (x₀ + x₀) * (y₀ + y₀) * (z₀ + z₀) = 8 * (3 * x₀ * y₀ * z₀) by ring]
    obtain ⟨x, y, z, τ, hxy, hyz, hperm⟩ := exists_perm_of_sorted_nat_triple x₀ y₀ z₀
    have hx_eq : x = ![x₀, y₀, z₀] (τ 0) := congrFun hperm 0
    have hy_eq : y = ![x₀, y₀, z₀] (τ 1) := congrFun hperm 1
    have hz_eq : z = ![x₀, y₀, z₀] (τ 2) := congrFun hperm 2
    have hcases := perm_vecCons_cases x₀ y₀ z₀ τ
    rw [← hx_eq, ← hy_eq, ← hz_eq] at hcases
    have hxyz : 3 * x * y * z = 4 * (x + y + z) := by
      rcases hcases with ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ |
          ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ <;>
        rw [hx', hy', hz'] <;>
        linarith [show 3 * x₀ * y₀ * z₀ = 3 * x₀ * z₀ * y₀ by ring,
          show 3 * x₀ * y₀ * z₀ = 3 * y₀ * x₀ * z₀ by ring,
          show 3 * x₀ * y₀ * z₀ = 3 * y₀ * z₀ * x₀ by ring,
          show 3 * x₀ * y₀ * z₀ = 3 * z₀ * x₀ * y₀ by ring,
          show 3 * x₀ * y₀ * z₀ = 3 * z₀ * y₀ * x₀ by ring]
    have hx_pos : 0 < x := by
      rcases hcases with ⟨hx', _, _⟩ | ⟨hx', _, _⟩ | ⟨hx', _, _⟩ |
        ⟨hx', _, _⟩ | ⟨hx', _, _⟩ | ⟨hx', _, _⟩ <;> rw [hx'] <;> assumption
    have hna_eq : na = y₀ + z₀ := by omega
    have hnb_eq : nb = x₀ + z₀ := by omega
    have hnc_eq : nc = x₀ + y₀ := by omega
    rcases three_mul_prod_eq_four_mul_sum_solutions hx_pos hxy hyz hxyz with
      ⟨hx1, hy2, hz6⟩ | ⟨hx2, hy2, hz2⟩
    · right
      refine areTrianglesCongruent_trans hcong ?_
      obtain ⟨hb02, hb12, hb01⟩ := equableTriangleB_dists
      have hmultiset : (na = 3 ∧ nb = 8 ∧ nc = 7) ∨ (na = 3 ∧ nb = 7 ∧ nc = 8) ∨
          (na = 8 ∧ nb = 3 ∧ nc = 7) ∨ (na = 8 ∧ nb = 7 ∧ nc = 3) ∨
          (na = 7 ∧ nb = 3 ∧ nc = 8) ∨ (na = 7 ∧ nb = 8 ∧ nc = 3) := by
        rcases hcases with ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ |
            ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ <;>
          (rw [hx'] at hx1; rw [hy'] at hy2; rw [hz'] at hz6; omega)
      rcases hmultiset with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB 1
          (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hda, hb02]; norm_num; ring)
          (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hdb, hb12]; norm_num; ring)
          (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hdc, hb01]; norm_num; ring)
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have hσ0 : σ 0 = 2 := by decide
        have hσ1 : σ 1 = 1 := by decide
        have hσ2 : σ 2 = 0 := by decide
        exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB σ
          (by rw [hσ0, hσ2, dist_comm, hda, hb02]; norm_num; ring)
          (by rw [hσ1, hσ2, dist_comm, hdc, hb12]; norm_num; ring)
          (by rw [hσ0, hσ1, dist_comm, hdb, hb01]; norm_num; ring)
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have hσ0 : σ 0 = 1 := by decide
        have hσ1 : σ 1 = 0 := by decide
        have hσ2 : σ 2 = 2 := by decide
        exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB σ
          (by rw [hσ0, hσ2, hdb, hb02]; norm_num; ring)
          (by rw [hσ1, hσ2, hda, hb12]; norm_num; ring)
          (by rw [hσ0, hσ1, dist_comm, hdc, hb01]; norm_num; ring)
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        have hσ0 : σ 0 = 1 := by decide
        have hσ1 : σ 1 = 2 := by decide
        have hσ2 : σ 2 = 0 := by decide
        exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB σ
          (by rw [hσ0, hσ2, dist_comm, hdc, hb02]; norm_num; ring)
          (by rw [hσ1, hσ2, dist_comm, hda, hb12]; norm_num; ring)
          (by rw [hσ0, hσ1, hdb, hb01]; norm_num; ring)
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
        have hσ0 : σ 0 = 2 := by decide
        have hσ1 : σ 1 = 0 := by decide
        have hσ2 : σ 2 = 1 := by decide
        exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB σ
          (by rw [hσ0, hσ2, dist_comm, hdb, hb02]; norm_num; ring)
          (by rw [hσ1, hσ2, hdc, hb12]; norm_num; ring)
          (by rw [hσ0, hσ1, dist_comm, hda, hb01]; norm_num; ring)
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have hσ0 : σ 0 = 0 := by decide
        have hσ1 : σ 1 = 2 := by decide
        have hσ2 : σ 2 = 1 := by decide
        exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleB σ
          (by rw [hσ0, hσ2, hdc, hb02]; norm_num; ring)
          (by rw [hσ1, hσ2, dist_comm, hdb, hb12]; norm_num; ring)
          (by rw [hσ0, hσ1, hda, hb01]; norm_num; ring)
    · left
      refine areTrianglesCongruent_trans hcong ?_
      obtain ⟨ha02, ha12, ha01⟩ := equableTriangleA_dists
      have hxyz_all2 : x₀ = 2 ∧ y₀ = 2 ∧ z₀ = 2 := by
        rcases hcases with ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ |
            ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ | ⟨hx', hy', hz'⟩ <;>
          (rw [hx'] at hx2; rw [hy'] at hy2; rw [hz'] at hz2; omega)
      have hna4 : na = 4 := by omega
      have hnb4 : nb = 4 := by omega
      have hnc4 : nc = 4 := by omega
      exact areTrianglesCongruent_of_perm_dists_eq t' equableTriangleA 1
        (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hda, hna4, ha02]; norm_num; ring)
        (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hdb, hnb4, ha12]; norm_num; ring)
        (by rw [Equiv.Perm.coe_one, id_eq, id_eq, hdc, hnc4, ha01]; norm_num; ring)
  · rintro (hA | hB)
    · rcases (areTrianglesCongruent_def t equableTriangleA).mp hA with ⟨f, σ, hσ⟩
      have hmap : t.map f.toAffineMap f.injective = equableTriangleA.reindex σ⁻¹ := by
        ext i
        have hp1 : (t.map f.toAffineMap f.injective).points i = f (t.points i) := rfl
        have hp2 : (equableTriangleA.reindex σ⁻¹).points i = equableTriangleA.points (σ i) := by
          simp only [Affine.Simplex.reindex_points, Function.comp_apply]
          exact congrArg equableTriangleA.points (DFunLike.congr_fun (Equiv.symm_symm σ) i)
        rw [hp1, hp2, hσ i]
      have heq_map : IsEquableTriangle (t.map f.toAffineMap f.injective) := by
        rw [hmap, isEquableTriangle_reindex]
        exact isEquableTriangle_equableTriangleA
      exact (isEquableTriangle_map t f.toAffineIsometry).mp heq_map
    · rcases (areTrianglesCongruent_def t equableTriangleB).mp hB with ⟨f, σ, hσ⟩
      have hmap : t.map f.toAffineMap f.injective = equableTriangleB.reindex σ⁻¹ := by
        ext i
        have hp1 : (t.map f.toAffineMap f.injective).points i = f (t.points i) := rfl
        have hp2 : (equableTriangleB.reindex σ⁻¹).points i = equableTriangleB.points (σ i) := by
          simp only [Affine.Simplex.reindex_points, Function.comp_apply]
          exact congrArg equableTriangleB.points (DFunLike.congr_fun (Equiv.symm_symm σ) i)
        rw [hp1, hp2, hσ i]
      have heq_map : IsEquableTriangle (t.map f.toAffineMap f.injective) := by
        rw [hmap, isEquableTriangle_reindex]
        exact isEquableTriangle_equableTriangleB
      exact (isEquableTriangle_map t f.toAffineIsometry).mp heq_map

/-- **Complete Two-Class Summary of Theorem 1**: `equableTriangleA` and `equableTriangleB` are two
non-congruent equable triangles on the Eisenstein lattice, and every equable triangle with
vertices in `eisensteinLattice` is congruent up to Euclidean motions to one of them. -/
theorem existsUnique_two_equable_eisenstein_classes :
    IsEquableTriangle equableTriangleA ∧
      IsEquableTriangle equableTriangleB ∧
      ¬ AreTrianglesCongruent equableTriangleA equableTriangleB ∧
      ∀ t : Affine.Triangle ℝ ℂ,
        (∀ i : Fin 3, t.points i ∈ eisensteinLattice) →
        IsEquableTriangle t →
        AreTrianglesCongruent t equableTriangleA ∨ AreTrianglesCongruent t equableTriangleB :=
  ⟨isEquableTriangle_equableTriangleA,
    isEquableTriangle_equableTriangleB,
    not_areTrianglesCongruent_equableTriangleA_equableTriangleB,
    fun t ht heq ↦ (equable_eisenstein_triangle_classification t ht).mp heq⟩

end Papers.arxiv_2309_04476
