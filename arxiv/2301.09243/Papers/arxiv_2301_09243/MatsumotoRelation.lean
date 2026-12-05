module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09243.RiemannRelation

/-!
# Matsumoto's Gaussian-Integer Theta Relation

This module specializes the $d = 1$ ($K = \mathbb{Q}(\sqrt{-1})$) Riemann-type theta relation
from `Papers.arxiv_2301_09243.RiemannRelation` to Matsumoto's Gaussian-integer theta relation
(`\label{MatRel}`, eq. (2.6)) of Nagano (`arXiv:2301.09243`), proving both the sharp repaired
identity and an explicit counterexample to the literal source formula:

1. **Gaussian half-integer quotient and Matsumoto's unitary matrix**:
   We define `gaussianHalfAddSubgroup` ($\frac{1}{1+i}\mathfrak{O}_K$),
   `gaussianIntAddSubgroup` ($\mathfrak{O}_K$), their quotient `gaussianHalfQuot` with explicit
   equivalence `gaussianHalfQuotEquivFin2` to $\mathrm{Fin}\,2$, the $g$-fold vector quotient
   `gaussianHalfVecQuot`, and Matsumoto's matrix
   $T = \frac{1 - i}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$
   (`matsumotoGaussianT`), identifying $G_1$ and $G_2$ with `gaussianHalfVecQuot g` via
   `thetaGroupG1MatsumotoEquiv` and `thetaGroupG2MatsumotoEquiv`.
2. **Repaired Matsumoto relation (`\label{MatRel}`, eq. (2.6))**:
   `matsumotoTheta_gaussian_rel_repaired` proves the exact identity for $\widecheck{\Theta}$
   (`matsumotoTheta 1`) for all $g \in \mathbb{N}$, $a_1, a_2, b_1, b_2 \in K^g$, and
   $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$.
3. **Counterexample to the literal eq. (2.6)**:
   `not_matsumotoTheta_rel_literal` refutes the literal eq. (2.6) at $g = 1$,
   $a_1 = a_2 = b_2 = 0$, $b_1 = (1/2)$, $W = i I_1$.

## Main declarations

* `gaussianHalfAddSubgroup`, `gaussianIntAddSubgroup`, `gaussianHalfQuot`,
  `gaussianHalfQuotMk`, `gaussianHalfQuotEquivFin2`, `gaussianHalfVecAddSubgroup`,
  `gaussianIntVecAddSubgroup`, `gaussianHalfVecQuot`, `gaussianHalfVecQuotMk`
* `matsumotoGaussianT`, `thetaGroupG1MatsumotoEquiv`, `thetaGroupG2MatsumotoEquiv`
* `matsumotoRepairedSummand_wellDef_left`, `matsumotoRepairedSummand_wellDef_right`,
  `matsumotoTheta_gaussian_rel_repaired`, `not_matsumotoTheta_rel_literal`

## Source correspondence

* Matsumoto's Gaussian-integer theta relation (`\label{MatRel}`, eq. (2.6), lines 769–791):
  `matsumotoGaussianT`, `gaussianHalfQuot`, `gaussianHalfVecQuot`,
  `thetaGroupG1MatsumotoEquiv`, `thetaGroupG2MatsumotoEquiv`,
  `matsumotoTheta_gaussian_rel_repaired`, `not_matsumotoTheta_rel_literal`.

## Formalization Notes

* **Erratum 4 (`\label{MatRel}`, eq. (2.6), lines 769–776)**: In the Gaussian-integer specialization
  ($K = \mathbb{Q}(\sqrt{-1})$) of Theorem 1.1 with
  $T = \frac{1 - \sqrt{-1}}{2}\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & -1 \end{smallmatrix}\bigr)$,
  $A_0 = (a_1 + a_2, a_1 - a_2)$, and $B_0 = (b_1 + b_2, b_1 - b_2)$, the left-hand characteristics
  $A_0 {}^t\overline{T}^{-1} = ((1 - i)a_1, (1 - i)a_2)$ and $B_0 T = ((1 - i)b_1, (1 - i)b_2)$
  carry the factor $1 - i$ rather than $1$, the right-hand characteristics are
  $(e + a_1 \pm a_2, f + b_1 \pm b_2)$ rather than $(e + (1 + i)a_j, f + (1 + i)b_j)$, and the
  exponential phase is $\exp(4\pi i\,\mathrm{Re}({}^t\overline{e}(f + b_1)))$ rather than
  $\exp(2\pi i\,\mathrm{Re}((1 + i){}^t(b_1 + b_2)\overline{f}))$. The literal eq. (2.6) fails at
  $g = 1$, $a_1 = a_2 = b_2 = 0$, $b_1 = (1/2)$, $W = i I_1$, where the LHS equals
  $2\,\widecheck{\Theta}\bigl[\begin{smallmatrix} 0 \\ 1/2 \end{smallmatrix}\bigr](i)^2 \ne 0$
  while the RHS cancels to $0$ (`not_matsumotoTheta_rel_literal`). The exact identity derived from
  Theorem 1.1 is proved in `matsumotoTheta_gaussian_rel_repaired`.
-/

public section

open Complex Filter Matrix NumberField Polynomial Topology
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

private lemma squarefree_one_nat : Squarefree (1 : ℕ) := squarefree_one

private lemma isIntegral_intCast_imagQuadField (d : ℕ) (k : ℤ) :
    IsIntegral ℤ (k : ImagQuadField d) := ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma isIntegral_omega_imagQuadField (d : ℕ) :
    IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField d) := by
  have hsq : (QuadraticAlgebra.omega : ImagQuadField d) ^ 2 = ⟨-(d : ℚ), 0⟩ := by
    ext <;> simp [sq]
  exact ⟨X ^ 2 + C (d : ℤ), monic_X_pow_add_C (d : ℤ) (by decide), by simp [hsq]⟩

private lemma isIntegral_omega_one : IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField 1) :=
  isIntegral_omega_imagQuadField 1

private lemma inv_natCast_imagQuadField (d n : ℕ) [NeZero d] [NeZero n] :
    ((n : ImagQuadField d)⁻¹ : ImagQuadField d) = ⟨(n : ℚ)⁻¹, 0⟩ := by
  have hn : (n : ImagQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply mul_left_cancel₀ hn; rw [mul_inv_cancel₀ hn]; ext <;> simp

private lemma isIntegral_imagQuadField_iff_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) := by
  rw [isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf z,
    coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ?_⟩⟩
  · exact ⟨⟨a, by simp [hab]⟩, ⟨b, by simp [hab]⟩⟩
  · ext <;> simp [ha, hb]

private noncomputable def finOneRingOfIntegersEquiv (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (Fin 1 → 𝓞 (ImagQuadField d)) ≃ ℤ × ℤ :=
  (Equiv.funUnique (Fin 1) (𝓞 (ImagQuadField d))).trans
    (ringOfIntegersCoordEquiv d hsf).symm.toEquiv

private lemma finOneRingOfIntegersEquiv_symm_apply {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (p : ℤ × ℤ) :
    (((finOneRingOfIntegersEquiv d hsf).symm p 0 : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
      ⟨(p.1 : ℚ), (p.2 : ℚ)⟩ := by
  change (((ringOfIntegersCoordEquiv d hsf) p : 𝓞 (ImagQuadField d)) : ImagQuadField d) = _
  ext <;> simp [ringOfIntegersCoordEquiv_apply, zsmul_eq_mul,
    coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]

private lemma exp_two_pi_I_ratCast_int (k : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℚ) : ℂ)) = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℚ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I k

private lemma exp_int_mul_pi_mul_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
  | negSucc n =>
    rw [Int.cast_negSucc, zpow_negSucc]
    have harg : (-(n + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) =
        -((n + 1 : ℕ) * (Real.pi * Complex.I)) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma re_dotProduct_imagQuadToComplex (d g : ℕ) (u v : Fin g → ImagQuadField d) :
    (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)).re =
      (((∑ i, star (u i) * v i).re : ℚ) : ℝ) := by
  have hdot : (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)) =
      imagQuadToComplex d (∑ i, star (u i) * v i) := by simp [dotProduct, map_sum]
  rw [hdot, re_imagQuadToComplex]

private lemma normSq_ofReal_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private lemma star_mul_I_mul_ofReal_add_mul_I (x y : ℝ) :
    star ((x : ℂ) + (y : ℂ) * Complex.I) * (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -(y : ℂ) ^ 2 * Complex.I * Complex.I_sq

/-! ### 1. Gaussian Half-Integer Quotients and Matsumoto's Unitary Matrix -/

section MatsumotoRelation

/-- Additive subgroup $\frac{1}{1 + i} \mathfrak{O}_K \subseteq \mathbb{Q}(\sqrt{-1})$ of Gaussian
half-integers $z$ with $(1 + i) z \in \mathbb{Z}[i]$. -/
def gaussianHalfAddSubgroup : AddSubgroup (ImagQuadField 1) where
  carrier := {z | IsIntegral ℤ ((1 + QuadraticAlgebra.omega) * z)}
  zero_mem' := by simpa using isIntegral_intCast_imagQuadField 1 0
  add_mem' hx hy := by simpa [mul_add] using hx.add hy
  neg_mem' hx := by simpa [mul_neg] using hx.neg

/-- Membership characterization in `gaussianHalfAddSubgroup`. -/
@[simp, grind =] theorem mem_gaussianHalfAddSubgroup_iff {z : ImagQuadField 1} :
    z ∈ gaussianHalfAddSubgroup ↔ IsIntegral ℤ ((1 + QuadraticAlgebra.omega) * z) := Iff.rfl

/-- Additive subgroup $\mathfrak{O}_K = \mathbb{Z}[i] \subseteq \mathbb{Q}(\sqrt{-1})$. -/
def gaussianIntAddSubgroup : AddSubgroup (ImagQuadField 1) where
  carrier := {z | IsIntegral ℤ z}
  zero_mem' := by simpa using isIntegral_intCast_imagQuadField 1 0
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg

/-- Membership characterization in `gaussianIntAddSubgroup`. -/
@[simp, grind =] theorem mem_gaussianIntAddSubgroup_iff {z : ImagQuadField 1} :
    z ∈ gaussianIntAddSubgroup ↔ IsIntegral ℤ z := Iff.rfl

/-- Finite quotient group $\frac{1}{1 + i} \mathfrak{O}_K / \mathfrak{O}_K$ for
$K = \mathbb{Q}(\sqrt{-1})$. -/
@[expose] def gaussianHalfQuot : Type :=
  ↥gaussianHalfAddSubgroup ⧸ gaussianIntAddSubgroup.addSubgroupOf gaussianHalfAddSubgroup

/-- Definitional unfolding of `gaussianHalfQuot`. -/
theorem gaussianHalfQuot_def :
    gaussianHalfQuot =
      (↥gaussianHalfAddSubgroup ⧸ gaussianIntAddSubgroup.addSubgroupOf gaussianHalfAddSubgroup) :=
  rfl

/-- Additive commutative group structure on `gaussianHalfQuot`. -/
instance instAddCommGroupGaussianHalfQuot : AddCommGroup gaussianHalfQuot :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Canonical quotient homomorphism onto `gaussianHalfQuot`. -/
@[expose] def gaussianHalfQuotMk : ↥gaussianHalfAddSubgroup →+ gaussianHalfQuot :=
  QuotientAddGroup.mk' _

private lemma gaussianHalfQuotMk_eq_zero_iff (z : ↥gaussianHalfAddSubgroup) :
    gaussianHalfQuotMk z = 0 ↔ z.1 ∈ gaussianIntAddSubgroup :=
  QuotientAddGroup.eq_zero_iff z

private lemma half_one_add_omega_mem_gaussianHalf :
    (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField 1) ∈ gaussianHalfAddSubgroup := by
  rw [mem_gaussianHalfAddSubgroup_iff]
  have hprod : (1 + QuadraticAlgebra.omega : ImagQuadField 1) * ⟨2⁻¹, 2⁻¹⟩ =
      QuadraticAlgebra.omega := by ext <;> simp; norm_num
  rw [hprod]; exact isIntegral_omega_one

/-- Explicit equivalence $\frac{1}{1 + i}\mathfrak{O}_K / \mathfrak{O}_K \simeq \mathrm{Fin}\,2$
sending $0 \mapsto 0$ and $\frac{1 + i}{2} + \mathbb{Z}[i] \mapsto 1$. -/
noncomputable def gaussianHalfQuotEquivFin2 : gaussianHalfQuot ≃ Fin 2 where
  toFun x := Quotient.liftOn' x
    (fun z ↦
      have hz := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp z.2
      ⟨((hz.1.choose + hz.2.choose) % 2).toNat, by omega⟩)
    (fun z₁ z₂ hz ↦ by
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hz)
      have h1 := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp z₁.2
      have h2 := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp z₂.2
      have hd := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) (-z₁.1 + z₂.1)).mp hrel
      have hsum_eq : (h2.1.choose + h2.2.choose : ℚ) - (h1.1.choose + h1.2.choose : ℚ) =
          2 * (hd.1.choose : ℚ) := by
        rw [← h1.1.choose_spec, ← h1.2.choose_spec, ← h2.1.choose_spec, ← h2.2.choose_spec,
          ← hd.1.choose_spec]
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_neg]; ring
      have hsum_int : h2.1.choose + h2.2.choose - (h1.1.choose + h1.2.choose) =
          2 * hd.1.choose := by exact_mod_cast hsum_eq
      have hmod : (h1.1.choose + h1.2.choose) % 2 = (h2.1.choose + h2.2.choose) % 2 := by omega
      exact Fin.ext (congrArg Int.toNat hmod))
  invFun k :=
    if k = 0 then 0
    else gaussianHalfQuotMk ⟨⟨2⁻¹, 2⁻¹⟩, half_one_add_omega_mem_gaussianHalf⟩
  left_inv x := Quotient.inductionOn' x fun z ↦ by
    have hz := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
      (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp z.2
    set a := hz.1.choose; set b := hz.2.choose
    have hre_z : z.1.re = ((a + b : ℚ)) * 2⁻¹ := by
      rw [← hz.1.choose_spec, ← hz.2.choose_spec]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring
    have him_z : z.1.im = ((b - a : ℚ)) * 2⁻¹ := by
      rw [← hz.1.choose_spec, ← hz.2.choose_spec]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]; ring
    change (if (⟨((a + b) % 2).toNat, by omega⟩ : Fin 2) = 0 then (0 : gaussianHalfQuot)
      else gaussianHalfQuotMk ⟨⟨2⁻¹, 2⁻¹⟩, half_one_add_omega_mem_gaussianHalf⟩) =
      gaussianHalfQuotMk z
    by_cases hm : ((a + b) % 2).toNat = 0
    · have hmod0 : (a + b) % 2 = 0 := by omega
      have hfin0 : (⟨((a + b) % 2).toNat, by omega⟩ : Fin 2) = 0 := Fin.ext hm
      simp only [hfin0, ↓reduceIte]
      symm
      rw [gaussianHalfQuotMk_eq_zero_iff]
      rw [mem_gaussianIntAddSubgroup_iff, isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1)]
      refine ⟨⟨(a + b) / 2, ?_⟩, ⟨(b - a) / 2, ?_⟩⟩
      · rw [hre_z]; have : (a : ℚ) + (b : ℚ) = 2 * (((a + b) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : a + b = 2 * ((a + b) / 2))
        linarith
      · rw [him_z]; have : (b : ℚ) - (a : ℚ) = 2 * (((b - a) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : b - a = 2 * ((b - a) / 2))
        linarith
    · have hmod1 : (a + b) % 2 = 1 := by omega
      have hne : (⟨((a + b) % 2).toNat, by omega⟩ : Fin 2) ≠ 0 := fun h0 ↦
        hm (congrArg Fin.val h0)
      simp only [hne, ↓reduceIte]
      rw [← sub_eq_zero, ← map_sub, gaussianHalfQuotMk_eq_zero_iff]
      change (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField 1) - z.1 ∈ gaussianIntAddSubgroup
      rw [mem_gaussianIntAddSubgroup_iff, isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1)]
      refine ⟨⟨-((a + b - 1) / 2), ?_⟩, ⟨-((b - a - 1) / 2), ?_⟩⟩
      · simp only [QuadraticAlgebra.re_sub, hre_z]
        have : (a : ℚ) + (b : ℚ) - 1 = 2 * (((a + b - 1) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : a + b - 1 = 2 * ((a + b - 1) / 2))
        push_cast; linarith
      · simp only [QuadraticAlgebra.im_sub, him_z]
        have : (b : ℚ) - (a : ℚ) - 1 = 2 * (((b - a - 1) / 2 : ℤ) : ℚ) := by
          exact_mod_cast (by omega : b - a - 1 = 2 * ((b - a - 1) / 2))
        push_cast; linarith
  right_inv k := by
    fin_cases k
    · change (Quotient.liftOn' (0 : gaussianHalfQuot) _ _) = 0
      have h0 : (0 : gaussianHalfQuot) = Quotient.mk'' (0 : ↥gaussianHalfAddSubgroup) := rfl
      rw [h0, Quotient.liftOn'_mk'']
      have hz := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp (0 : ↥gaussianHalfAddSubgroup).2
      have ha : hz.1.choose = 0 := by simpa using hz.1.choose_spec.symm
      have hb : hz.2.choose = 0 := by simpa using hz.2.choose_spec.symm
      ext
      change ((hz.1.choose + hz.2.choose) % 2).toNat = 0
      rw [ha, hb]; decide
    · have h1 : (1 : Fin 2) ≠ 0 := by decide
      change Quotient.liftOn'
        (if (1 : Fin 2) = 0 then (0 : gaussianHalfQuot)
          else gaussianHalfQuotMk ⟨⟨2⁻¹, 2⁻¹⟩, half_one_add_omega_mem_gaussianHalf⟩) _ _ = 1
      simp only [h1, ↓reduceIte]
      change (Quotient.liftOn'
        (Quotient.mk''
          (⟨⟨2⁻¹, 2⁻¹⟩, half_one_add_omega_mem_gaussianHalf⟩ : ↥gaussianHalfAddSubgroup)) _ _) = 1
      rw [Quotient.liftOn'_mk'']
      let hz := (isIntegral_imagQuadField_iff_ne_one squarefree_one_nat
        (by decide : (-(1 : ℤ)) % 4 ≠ 1) _).mp half_one_add_omega_mem_gaussianHalf
      have ha : hz.1.choose = 0 := by
        have h := hz.1.choose_spec
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one,
          QuadraticAlgebra.im_omega] at h
        norm_num at h; simpa using h.symm
      have hb : hz.2.choose = 1 := by
        have h : ((1 + QuadraticAlgebra.omega : ImagQuadField 1) * ⟨2⁻¹, 2⁻¹⟩).im = 1 := by
          simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one,
            QuadraticAlgebra.re_omega, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one,
            QuadraticAlgebra.im_omega]
          norm_num
        have hq : ((hz.2.choose : ℤ) : ℚ) = ((1 : ℤ) : ℚ) :=
          hz.2.choose_spec.symm.trans h
        exact Int.cast_inj.mp hq
      refine Fin.ext ?_
      change ((_ + _) % (2 : ℤ)).toNat = 1
      rw [congrArg Exists.choose (Subsingleton.elim _ hz.1),
        congrArg Exists.choose (Subsingleton.elim _ hz.2), ha, hb]
      decide

/-- `Fintype` instance on `gaussianHalfQuot`. -/
noncomputable instance instFintypeGaussianHalfQuot : Fintype gaussianHalfQuot :=
  Fintype.ofEquiv (Fin 2) gaussianHalfQuotEquivFin2.symm

/-- Vector subgroup $(\frac{1}{1 + i} \mathfrak{O}_K)^g \subseteq \mathbb{Q}(\sqrt{-1})^g$. -/
def gaussianHalfVecAddSubgroup (g : ℕ) : AddSubgroup (Fin g → ImagQuadField 1) where
  carrier := {v | ∀ i, v i ∈ gaussianHalfAddSubgroup}
  zero_mem' _ := zero_mem _
  add_mem' hv hw i := add_mem (hv i) (hw i)
  neg_mem' hv i := neg_mem (hv i)

/-- Vector subgroup $\mathfrak{O}_K^g \subseteq \mathbb{Q}(\sqrt{-1})^g$. -/
def gaussianIntVecAddSubgroup (g : ℕ) : AddSubgroup (Fin g → ImagQuadField 1) where
  carrier := {v | ∀ i, IsIntegral ℤ (v i)}
  zero_mem' _ := by simpa using isIntegral_intCast_imagQuadField 1 0
  add_mem' hv hw i := (hv i).add (hw i)
  neg_mem' hv i := (hv i).neg

/-- Finite quotient group $(\frac{1}{1 + i} \mathfrak{O}_K / \mathfrak{O}_K)^g$. -/
@[expose] def gaussianHalfVecQuot (g : ℕ) : Type :=
  ↥(gaussianHalfVecAddSubgroup g) ⧸
    (gaussianIntVecAddSubgroup g).addSubgroupOf (gaussianHalfVecAddSubgroup g)

/-- Definitional unfolding of `gaussianHalfVecQuot`. -/
theorem gaussianHalfVecQuot_def (g : ℕ) :
    gaussianHalfVecQuot g =
      (↥(gaussianHalfVecAddSubgroup g) ⧸
        (gaussianIntVecAddSubgroup g).addSubgroupOf (gaussianHalfVecAddSubgroup g)) := rfl

/-- Additive commutative group structure on `gaussianHalfVecQuot g`. -/
instance instAddCommGroupGaussianHalfVecQuot (g : ℕ) : AddCommGroup (gaussianHalfVecQuot g) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Canonical quotient homomorphism onto `gaussianHalfVecQuot g`. -/
@[expose] def gaussianHalfVecQuotMk (g : ℕ) :
    ↥(gaussianHalfVecAddSubgroup g) →+ gaussianHalfVecQuot g :=
  QuotientAddGroup.mk' _

private lemma gaussianHalfVecQuotMk_eq_zero_iff {g : ℕ}
    (v : ↥(gaussianHalfVecAddSubgroup g)) :
    gaussianHalfVecQuotMk g v = 0 ↔ v.1 ∈ gaussianIntVecAddSubgroup g :=
  QuotientAddGroup.eq_zero_iff v

/-- Induction principle on `gaussianHalfVecQuot g` along `gaussianHalfVecQuotMk g`. -/
theorem gaussianHalfVecQuot_inductionOn {g : ℕ} {motive : gaussianHalfVecQuot g → Prop}
    (x : gaussianHalfVecQuot g)
    (h : ∀ v : ↥(gaussianHalfVecAddSubgroup g), motive (gaussianHalfVecQuotMk g v)) :
    motive x :=
  Quotient.inductionOn' x h

/-- Congruence principle for `Quotient.liftOn'` on `gaussianHalfVecQuot g`. -/
theorem gaussianHalfVecQuot_liftOn_congr {g : ℕ} {α : Type*}
    {f₁ f₂ : ↥(gaussianHalfVecAddSubgroup g) → α}
    {hf₁ : ∀ a b, QuotientAddGroup.leftRel _ a b → f₁ a = f₁ b}
    {hf₂ : ∀ a b, QuotientAddGroup.leftRel _ a b → f₂ a = f₂ b}
    (x : gaussianHalfVecQuot g) (h : ∀ v, f₁ v = f₂ v) :
    Quotient.liftOn' x f₁ hf₁ = Quotient.liftOn' x f₂ hf₂ :=
  Quotient.inductionOn' x h

/-- Coordinate equivalence $(\frac{1}{1 + i}\mathfrak{O}_K / \mathfrak{O}_K)^g \simeq
(\mathrm{Fin}\,g \to \frac{1}{1 + i}\mathfrak{O}_K / \mathfrak{O}_K)$. -/
noncomputable def gaussianHalfVecQuotEquivPi (g : ℕ) :
    gaussianHalfVecQuot g ≃ (Fin g → gaussianHalfQuot) where
  toFun x := Quotient.liftOn' x
    (fun v i ↦ gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩)
    (fun v₁ v₂ hv ↦ funext fun i ↦ by
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hv)
      rw [← sub_eq_zero, ← map_sub, gaussianHalfQuotMk_eq_zero_iff]
      change v₁.1 i - v₂.1 i ∈ gaussianIntAddSubgroup
      have heq : v₁.1 i - v₂.1 i = -((-v₁.1 + v₂.1) i) := by simp [sub_eq_add_neg, add_comm]
      rw [heq]; exact neg_mem (hrel i))
  invFun f := gaussianHalfVecQuotMk g
    (⟨fun i ↦ (Quotient.out (f i)).1, fun i ↦ (Quotient.out (f i)).2⟩ :
      ↥(gaussianHalfVecAddSubgroup g))
  left_inv := Quotient.ind' fun v ↦ by
    dsimp only
    have hv_eq : Quotient.mk'' v = gaussianHalfVecQuotMk g v := rfl
    rw [Quotient.liftOn'_mk'', hv_eq, ← sub_eq_zero, ← map_sub,
      gaussianHalfVecQuotMk_eq_zero_iff]
    intro i
    change (Quotient.out (gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩)).1 - v.1 i ∈
      gaussianIntAddSubgroup
    have hout : Quotient.mk'' (Quotient.out (gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩)) =
        gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩ := Quotient.out_eq' _
    have hmem := AddSubgroup.mem_addSubgroupOf.mp
      (QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hout))
    have heq : (Quotient.out (gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩)).1 - v.1 i =
        -(-(Quotient.out (gaussianHalfQuotMk ⟨v.1 i, v.2 i⟩)).1 + v.1 i) := by abel
    rw [heq]; exact neg_mem hmem
  right_inv f := funext fun i ↦ by
    dsimp only [gaussianHalfVecQuotMk, QuotientAddGroup.mk'_apply, Quotient.liftOn'_mk'']
    exact Quotient.out_eq' _

/-- `Fintype` instance on `gaussianHalfVecQuot g`. -/
noncomputable instance instFintypeGaussianHalfVecQuot (g : ℕ) : Fintype (gaussianHalfVecQuot g) :=
  Fintype.ofEquiv (Fin g → gaussianHalfQuot) (gaussianHalfVecQuotEquivPi g).symm

private lemma card_gaussianHalfVecQuot (g : ℕ) :
    Fintype.card (gaussianHalfVecQuot g) = 2 ^ g := by
  rw [Fintype.card_congr (gaussianHalfVecQuotEquivPi g), Fintype.card_fun,
    Fintype.card_congr gaussianHalfQuotEquivFin2, Fintype.card_fin, Fintype.card_fin]

/-- Matsumoto's unitary matrix
$T = \frac{1 - \sqrt{-1}}{2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{Q}(\sqrt{-1}))$. -/
@[expose] def matsumotoGaussianT : GL (Fin 2) (ImagQuadField 1) where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -⟨2⁻¹, -2⁻¹⟩ else ⟨2⁻¹, -2⁻¹⟩
  inv := Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -⟨2⁻¹, 2⁻¹⟩ else ⟨2⁻¹, 2⁻¹⟩
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      { simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.ext_iff]
        ext <;> norm_num }
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      { simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
          Fin.ext_iff]
        ext <;> norm_num }

/-- Definitional unfolding of `matsumotoGaussianT`. -/
theorem matsumotoGaussianT_def :
    matsumotoGaussianT.val =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then -⟨2⁻¹, -2⁻¹⟩ else ⟨2⁻¹, -2⁻¹⟩) := rfl

private lemma matsumotoGaussianT_conjTranspose_eq_inv :
    (matsumotoGaussianT.val)ᴴ = matsumotoGaussianT⁻¹.val :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [matsumotoGaussianT, Matrix.conjTranspose_apply]

private lemma mem_rightMulMatsumotoInv_iff {g : ℕ}
    (M : Matrix (Fin g) (Fin 2) (ImagQuadField 1)) :
    M ∈ rightMulIntMatAddSubgroup 1 g 2 matsumotoGaussianT⁻¹.val ↔
      (∀ i, M i 0 ∈ gaussianHalfAddSubgroup) ∧
      (∀ i, IsIntegral ℤ ((M i 0 - M i 1) * ⟨2⁻¹, -2⁻¹⟩)) := by
  rw [mem_rightMulIntMatAddSubgroup_inv_iff matsumotoGaussianT M, mem_intMatAddSubgroup_iff]
  have hcol0 : ∀ i : Fin g,
      (M * matsumotoGaussianT.val) i 0 = (M i 0 + M i 1) * ⟨2⁻¹, -2⁻¹⟩ := fun i ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matsumotoGaussianT, Matrix.of_apply,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, and_false, ↓reduceIte]; ring
  have hcol1 : ∀ i : Fin g,
      (M * matsumotoGaussianT.val) i 1 = (M i 0 - M i 1) * ⟨2⁻¹, -2⁻¹⟩ := fun i ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matsumotoGaussianT, Matrix.of_apply,
      Fin.zero_eq_one_iff, Nat.succ_ne_self, false_and, and_self, ↓reduceIte]; ring
  constructor
  · intro hM
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hu := hM i 0; have hv := hM i 1
      rw [hcol0] at hu; rw [hcol1] at hv
      rw [mem_gaussianHalfAddSubgroup_iff]
      have hsum : (M i 0 + M i 1) * ⟨2⁻¹, -2⁻¹⟩ + (M i 0 - M i 1) * ⟨2⁻¹, -2⁻¹⟩ =
          (2 : ImagQuadField 1) * (M i 0 * ⟨2⁻¹, -2⁻¹⟩) := by ring
      have hprod : (1 + QuadraticAlgebra.omega : ImagQuadField 1) * M i 0 =
          QuadraticAlgebra.omega * ((2 : ImagQuadField 1) * (M i 0 * ⟨2⁻¹, -2⁻¹⟩)) := by
        ext <;> simp <;> ring
      rw [hprod, ← hsum]; exact isIntegral_omega_one.mul (hu.add hv)
    · have hv := hM i 1; rw [hcol1] at hv; exact hv
  · rintro ⟨h0, hdiff⟩ i j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hcol0]
      have h0i : IsIntegral ℤ ((1 + QuadraticAlgebra.omega : ImagQuadField 1) * M i 0) := h0 i
      have h2m : (2 : ImagQuadField 1) * (M i 0 * ⟨2⁻¹, -2⁻¹⟩) =
          (-QuadraticAlgebra.omega) * ((1 + QuadraticAlgebra.omega) * M i 0) := by
        ext <;> simp <;> ring
      have heq : (M i 0 + M i 1) * ⟨2⁻¹, -2⁻¹⟩ =
          (2 : ImagQuadField 1) * (M i 0 * ⟨2⁻¹, -2⁻¹⟩) -
            (M i 0 - M i 1) * ⟨2⁻¹, -2⁻¹⟩ := by ring
      rw [heq, h2m]; exact (isIntegral_omega_one.neg.mul h0i).sub (hdiff i)
    · rw [hcol1]; exact hdiff i

private noncomputable def thetaGroupMatsumotoEquivAux {g : ℕ}
    (H : AddSubgroup (Matrix (Fin g) (Fin 2) (ImagQuadField 1)))
    (hH : ∀ M, M ∈ H ↔
      (∀ i, M i 0 ∈ gaussianHalfAddSubgroup) ∧
      (∀ i, IsIntegral ℤ ((M i 0 - M i 1) * ⟨2⁻¹, -2⁻¹⟩))) :
    (↥H ⧸ (intMatAddSubgroup 1 g 2).addSubgroupOf H) ≃ gaussianHalfVecQuot g where
  toFun A := Quotient.liftOn' A
    (fun M ↦ gaussianHalfVecQuotMk g ⟨fun i ↦ M.1 i 0, ((hH M.1).mp M.2).1⟩)
    (fun M₁ M₂ hM ↦ by
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hM)
      rw [← sub_eq_zero, ← map_sub, gaussianHalfVecQuotMk_eq_zero_iff]
      intro i
      change M₁.1 i 0 - M₂.1 i 0 ∈ gaussianIntAddSubgroup
      have heq : M₁.1 i 0 - M₂.1 i 0 = -((-M₁.1 + M₂.1) i 0) := by simp [sub_eq_add_neg, add_comm]
      rw [heq]; exact (mem_intMatAddSubgroup_iff.mp hrel i 0).neg)
  invFun e := Quotient.liftOn' e
    (fun v ↦ QuotientAddGroup.mk' ((intMatAddSubgroup 1 g 2).addSubgroupOf H)
      (⟨Matrix.of fun i (_ : Fin 2) ↦ v.1 i,
        (hH _).mpr ⟨v.2, fun i ↦ by simp [isIntegral_zero]⟩⟩ : ↥H))
    (fun v₁ v₂ hv ↦ by
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hv)
      rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_intMatAddSubgroup_iff]
      intro i j
      simp only [AddSubgroup.coe_sub, Matrix.sub_apply, Matrix.of_apply]
      have heq : v₁.1 i - v₂.1 i = -((-v₁.1 + v₂.1) i) := by simp [sub_eq_add_neg, add_comm]
      rw [heq]; exact (hrel i).neg)
  left_inv A := Quotient.inductionOn' A fun M ↦ by
    change Quotient.liftOn' (gaussianHalfVecQuotMk g _) _ _ = Quotient.mk'' M
    dsimp only [gaussianHalfVecQuotMk, QuotientAddGroup.mk'_apply, Quotient.liftOn'_mk'']
    have hmk : QuotientAddGroup.mk' ((intMatAddSubgroup 1 g 2).addSubgroupOf H)
        (⟨Matrix.of fun i (_ : Fin 2) ↦ M.1 i 0,
          (hH _).mpr ⟨((hH M.1).mp M.2).1, fun i ↦ by simp [isIntegral_zero]⟩⟩ : ↥H) =
        QuotientAddGroup.mk' ((intMatAddSubgroup 1 g 2).addSubgroupOf H) M := by
      rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_intMatAddSubgroup_iff]
      intro i j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · simp [isIntegral_zero]
      · simp only [AddSubgroup.coe_sub, Matrix.sub_apply, Matrix.of_apply]
        have hdiff := ((hH M.1).mp M.2).2 i
        have heq : M.1 i 0 - M.1 i 1 =
            (1 + QuadraticAlgebra.omega) * ((M.1 i 0 - M.1 i 1) * ⟨2⁻¹, -2⁻¹⟩) := by
          ext <;> simp <;> ring
        rw [heq]; exact (isIntegral_one.add isIntegral_omega_one).mul hdiff
    exact hmk
  right_inv e := Quotient.inductionOn' e fun v ↦ by
    change Quotient.liftOn' (QuotientAddGroup.mk' _ _) _ _ = Quotient.mk'' v
    dsimp only [QuotientAddGroup.mk'_apply, Quotient.liftOn'_mk'']; rfl

/-- Explicit bijection $G_2 \simeq (\frac{1}{1 + i}\mathfrak{O}_K / \mathfrak{O}_K)^g$ for
`matsumotoGaussianT`. -/
noncomputable def thetaGroupG2MatsumotoEquiv (g : ℕ) :
    thetaGroupG2 1 g 2 matsumotoGaussianT ≃ gaussianHalfVecQuot g :=
  thetaGroupMatsumotoEquivAux _ mem_rightMulMatsumotoInv_iff

/-- Explicit bijection $G_1 \simeq (\frac{1}{1 + i}\mathfrak{O}_K / \mathfrak{O}_K)^g$ for
`matsumotoGaussianT` (using $T^H = T^{-1}$). -/
noncomputable def thetaGroupG1MatsumotoEquiv (g : ℕ) :
    thetaGroupG1 1 g 2 matsumotoGaussianT ≃ gaussianHalfVecQuot g :=
  thetaGroupMatsumotoEquivAux _ fun M ↦ by
    rw [matsumotoGaussianT_conjTranspose_eq_inv]; exact mem_rightMulMatsumotoInv_iff M

/-! ### 2. Repaired Matsumoto Relation and Literal Counterexample -/

/-- Left coset invariance of the repaired Matsumoto summand on `gaussianHalfVecQuot g`. -/
theorem matsumotoRepairedSummand_wellDef_left {g : ℕ}
    (a₁ a₂ b₁ b₂ : Fin g → ImagQuadField 1) (W : Matrix (Fin g) (Fin g) ℂ)
    (f' : ↥(gaussianHalfVecAddSubgroup g))
    (e₁ e₂ : ↥(gaussianHalfVecAddSubgroup g))
    (he : QuotientAddGroup.leftRel
      ((gaussianIntVecAddSubgroup g).addSubgroupOf (gaussianHalfVecAddSubgroup g)) e₁ e₂) :
    Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e₁.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
      matsumotoTheta 1 (fun i ↦ e₁.1 i + a₁ i + a₂ i) (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
      matsumotoTheta 1 (fun i ↦ e₁.1 i + a₁ i - a₂ i) (fun i ↦ f'.1 i + b₁ i - b₂ i) W =
    Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e₂.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
      matsumotoTheta 1 (fun i ↦ e₂.1 i + a₁ i + a₂ i) (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
      matsumotoTheta 1 (fun i ↦ e₂.1 i + a₁ i - a₂ i) (fun i ↦ f'.1 i + b₁ i - b₂ i) W := by
  have hd4 : (-(1 : ℤ)) % 4 ≠ 1 := by decide
  have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp he)
  let ν : Fin g → 𝓞 (ImagQuadField 1) := fun i ↦ ⟨(-e₁.1 + e₂.1) i, hrel i⟩
  have hshift_e : ∀ (c d : Fin g → ImagQuadField 1),
      matsumotoTheta 1 (fun i ↦ e₂.1 i + c i) d W =
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((∑ i : Fin g, star (ν i : ImagQuadField 1) * d i).re : ℚ) : ℂ)) *
        matsumotoTheta 1 (fun i ↦ e₁.1 i + c i) d W := by
    intro c d
    have hvec_eq : (fun i ↦ e₂.1 i + c i) =
        (fun i ↦ e₁.1 i + c i) + fun i ↦ (ν i : ImagQuadField 1) := by
      funext i; simp only [Pi.add_apply]
      change e₂.1 i + c i = (e₁.1 i + c i) + (-e₁.1 i + e₂.1 i); abel
    have h1 := hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4
      (fun i ↦ e₂.1 i + c i) d W
    have h2 := hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4
      (fun i ↦ e₁.1 i + c i) d W
    have hper : hermitianThetaVec 1 (fun i ↦ e₂.1 i + c i) d W =
        hermitianThetaVec 1 (fun i ↦ e₁.1 i + c i) d W := by
      rw [hvec_eq]; exact hermitianThetaVec_add_int 1 _ d ν W
    rw [hper, h2] at h1
    have hmul := congrArg (Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e₂.1 i + c i) * d i).re : ℚ) : ℂ)) * ·) h1.symm
    dsimp only at hmul
    rw [← mul_assoc, ← Complex.exp_add] at hmul
    have hzero_arg : -2 * (Real.pi : ℂ) * Complex.I *
        (((∑ i : Fin g, star (e₂.1 i + c i) * d i).re : ℚ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
        (((∑ i : Fin g, star (e₂.1 i + c i) * d i).re : ℚ) : ℂ) = 0 := by ring
    rw [hzero_arg, Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.exp_add] at hmul
    rw [hmul]; congr 2
    have hsum_alg : (∑ i : Fin g, star (e₁.1 i + c i) * d i) -
        (∑ i : Fin g, star (e₂.1 i + c i) * d i) =
        -(∑ i : Fin g, star (ν i : ImagQuadField 1) * d i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hνi : (ν i : ImagQuadField 1) = -e₁.1 i + e₂.1 i := rfl
      rw [hνi, star_add, star_add, star_add, star_neg]; ring
    have hre : (((∑ i : Fin g, star (e₁.1 i + c i) * d i).re : ℚ) : ℂ) -
        (((∑ i : Fin g, star (e₂.1 i + c i) * d i).re : ℚ) : ℂ) =
        -(((∑ i : Fin g, star (ν i : ImagQuadField 1) * d i).re : ℚ) : ℂ) := by
      exact_mod_cast (by rw [← QuadraticAlgebra.re_sub, hsum_alg, QuadraticAlgebra.re_neg])
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hre
  simp only [add_assoc, add_sub_assoc]
  rw [hshift_e (fun i ↦ a₁ i + a₂ i) (fun i ↦ f'.1 i + (b₁ i + b₂ i)),
    hshift_e (fun i ↦ a₁ i - a₂ i) (fun i ↦ f'.1 i + (b₁ i - b₂ i))]
  have hexp_eq : Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e₁.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) =
      Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e₂.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (ν i : ImagQuadField 1) *
          (f'.1 i + (b₁ i + b₂ i))).re : ℚ) : ℂ)) *
      Complex.exp (-2 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (ν i : ImagQuadField 1) *
          (f'.1 i + (b₁ i - b₂ i))).re : ℚ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hsum_alg : (2 : ImagQuadField 1) * (∑ i : Fin g, star (e₂.1 i) * (f'.1 i + b₁ i)) -
        (∑ i : Fin g, star (ν i : ImagQuadField 1) * (f'.1 i + (b₁ i + b₂ i))) -
        (∑ i : Fin g, star (ν i : ImagQuadField 1) * (f'.1 i + (b₁ i - b₂ i))) =
        (2 : ImagQuadField 1) * (∑ i : Fin g, star (e₁.1 i) * (f'.1 i + b₁ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hνi : (ν i : ImagQuadField 1) = -e₁.1 i + e₂.1 i := rfl
      rw [hνi, star_add, star_neg]; ring
    have hre := congrArg QuadraticAlgebra.re hsum_alg
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, mul_zero, zero_mul, add_zero] at hre
    have hreℂ : 2 * (((∑ i : Fin g, star (e₂.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ) -
        (((∑ i : Fin g,
          star (ν i : ImagQuadField 1) * (f'.1 i + (b₁ i + b₂ i))).re : ℚ) : ℂ) -
        (((∑ i : Fin g,
          star (ν i : ImagQuadField 1) * (f'.1 i + (b₁ i - b₂ i))).re : ℚ) : ℂ) =
        2 * (((∑ i : Fin g, star (e₁.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ) := by
      exact_mod_cast hre
    linear_combination -(2 * (Real.pi : ℂ) * Complex.I) * hreℂ
  rw [hexp_eq]; ring

/-- Right coset invariance of the repaired Matsumoto summand on `gaussianHalfVecQuot g`. -/
theorem matsumotoRepairedSummand_wellDef_right {g : ℕ}
    (a₁ a₂ b₁ b₂ : Fin g → ImagQuadField 1) (W : Matrix (Fin g) (Fin g) ℂ)
    (e' : ↥(gaussianHalfVecAddSubgroup g))
    (f₁ f₂ : ↥(gaussianHalfVecAddSubgroup g))
    (hf : QuotientAddGroup.leftRel
      ((gaussianIntVecAddSubgroup g).addSubgroupOf (gaussianHalfVecAddSubgroup g)) f₁ f₂) :
    Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e'.1 i) * (f₁.1 i + b₁ i)).re : ℚ) : ℂ)) *
      matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i) (fun i ↦ f₁.1 i + b₁ i + b₂ i) W *
      matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i) (fun i ↦ f₁.1 i + b₁ i - b₂ i) W =
    Complex.exp (4 * ↑Real.pi * Complex.I *
        (((∑ i : Fin g, star (e'.1 i) * (f₂.1 i + b₁ i)).re : ℚ) : ℂ)) *
      matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i) (fun i ↦ f₂.1 i + b₁ i + b₂ i) W *
      matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i) (fun i ↦ f₂.1 i + b₁ i - b₂ i) W := by
  have hd4 : (-(1 : ℤ)) % 4 ≠ 1 := by decide
  have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hf)
  have hshift_f : ∀ (c d : Fin g → ImagQuadField 1),
      matsumotoTheta 1 c (fun i ↦ f₂.1 i + d i) W =
        matsumotoTheta 1 c (fun i ↦ f₁.1 i + d i) W := by
    intro c d
    rw [matsumotoTheta_def, matsumotoTheta_def]
    refine tsum_congr fun n ↦ ?_
    rw [matsumotoThetaTerm_of_mod_four_ne_one hd4, matsumotoThetaTerm_of_mod_four_ne_one hd4]
    dsimp only
    have hprod_int : IsIntegral ℤ (∑ i : Fin g,
        star (n i : ImagQuadField 1) * (-f₁.1 i + f₂.1 i)) :=
      IsIntegral.sum _ fun i _ ↦
        (isIntegral_star_iff.mpr (RingOfIntegers.isIntegral_coe (n i))).mul (hrel i)
    obtain ⟨k, m, hm⟩ :=
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta squarefree_one_nat _).mp hprod_int
    have hre_k : (∑ i : Fin g, star (n i : ImagQuadField 1) * (-f₁.1 i + f₂.1 i)).re = k := by
      have hre := congrArg QuadraticAlgebra.re hm
      rw [coe_imagQuadDelta_of_mod_four_ne_one squarefree_one_nat hd4] at hre; simpa using hre
    have hunit : Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑(star (fun i ↦ imagQuadToComplex 1 (n i : ImagQuadField 1)) ⬝ᵥ
          fun i ↦ imagQuadToComplex 1 (-f₁.1 i + f₂.1 i)).re) = 1 := by
      rw [re_dotProduct_imagQuadToComplex, hre_k]; exact exp_two_pi_I_ratCast_int k
    rw [Complex.exp_add, Complex.exp_add]
    congr 1
    rw [← mul_one (Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑(star (fun i ↦ imagQuadToComplex 1 (n i : ImagQuadField 1)) ⬝ᵥ
          fun i ↦ imagQuadToComplex 1 (f₁.1 i + d i)).re)), ← hunit, ← Complex.exp_add]
    congr 1
    have halg : (∑ i : Fin g, star (n i : ImagQuadField 1) * (f₂.1 i + d i)).re =
        (∑ i : Fin g, star (n i : ImagQuadField 1) * (f₁.1 i + d i)).re +
        (∑ i : Fin g, star (n i : ImagQuadField 1) * (-f₁.1 i + f₂.1 i)).re := by
      rw [← QuadraticAlgebra.re_add]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [re_dotProduct_imagQuadToComplex, re_dotProduct_imagQuadToComplex,
      re_dotProduct_imagQuadToComplex, halg, Rat.cast_add, Complex.ofReal_add]
    ring
  have h1 := hshift_f (fun i ↦ e'.1 i + a₁ i + a₂ i) (fun i ↦ b₁ i + b₂ i)
  have h2 := hshift_f (fun i ↦ e'.1 i + a₁ i - a₂ i) (fun i ↦ b₁ i - b₂ i)
  simp only [← add_assoc, ← add_sub_assoc] at h1 h2
  rw [h1, h2]; congr 2
  have h2e : ∀ i : Fin g, IsIntegral ℤ ((2 : ImagQuadField 1) * star (e'.1 i)) := fun i ↦ by
    have hprod : (2 : ImagQuadField 1) * star (e'.1 i) =
        (1 + QuadraticAlgebra.omega) * star ((1 + QuadraticAlgebra.omega) * e'.1 i) := by
      ext <;> simp <;> ring
    rw [hprod]
    exact (isIntegral_one.add isIntegral_omega_one).mul (isIntegral_star_iff.mpr (e'.2 i))
  have hprod_int : IsIntegral ℤ (∑ i : Fin g,
      (2 : ImagQuadField 1) * star (e'.1 i) * (-f₁.1 i + f₂.1 i)) :=
    IsIntegral.sum _ fun i _ ↦ (h2e i).mul (hrel i)
  obtain ⟨k, m, hm⟩ :=
    (isIntegral_iff_exists_int_add_mul_imagQuadDelta squarefree_one_nat _).mp hprod_int
  have hre_k :
      (∑ i : Fin g, (2 : ImagQuadField 1) * star (e'.1 i) * (-f₁.1 i + f₂.1 i)).re = k := by
    have hre := congrArg QuadraticAlgebra.re hm
    rw [coe_imagQuadDelta_of_mod_four_ne_one squarefree_one_nat hd4] at hre; simpa using hre
  have hunit : Complex.exp (2 * ↑Real.pi * Complex.I *
      (((∑ i : Fin g,
        (2 : ImagQuadField 1) * star (e'.1 i) * (-f₁.1 i + f₂.1 i)).re : ℚ) : ℂ)) =
      1 := by rw [hre_k]; exact exp_two_pi_I_ratCast_int k
  rw [← mul_one (Complex.exp _), ← hunit, ← Complex.exp_add]; congr 1
  have hsum_alg : (2 : ImagQuadField 1) * (∑ i : Fin g, star (e'.1 i) * (f₁.1 i + b₁ i)) +
      (∑ i : Fin g, (2 : ImagQuadField 1) * star (e'.1 i) * (-f₁.1 i + f₂.1 i)) =
      (2 : ImagQuadField 1) * (∑ i : Fin g, star (e'.1 i) * (f₂.1 i + b₁ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hre := congrArg QuadraticAlgebra.re hsum_alg
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat, mul_zero, zero_mul, add_zero] at hre
  have hreℂ : 2 * (((∑ i : Fin g, star (e'.1 i) * (f₁.1 i + b₁ i)).re : ℚ) : ℂ) +
      (((∑ i : Fin g,
        (2 : ImagQuadField 1) * star (e'.1 i) * (-f₁.1 i + f₂.1 i)).re : ℚ) : ℂ) =
      2 * (((∑ i : Fin g, star (e'.1 i) * (f₂.1 i + b₁ i)).re : ℚ) : ℂ) := by
    exact_mod_cast hre
  linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hreℂ

/-- **Matsumoto's Gaussian-integer theta relation (`\label{MatRel}`, eq. (2.6), repaired)**:
for $K = \mathbb{Q}(\sqrt{-1})$, $a_1, a_2, b_1, b_2 \in K^g$, and
$W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$$2^g \widecheck{\Theta}\begin{bmatrix} (1 - i)a_1 \\ (1 - i)b_1 \end{bmatrix}(W) \cdot
\widecheck{\Theta}\begin{bmatrix} (1 - i)a_2 \\ (1 - i)b_2 \end{bmatrix}(W) =
\sum_{e, f \in (\frac{1}{1+i}\mathfrak{O}_K / \mathfrak{O}_K)^g}
\exp\Bigl(4\pi i\,\mathrm{Re}({}^t\overline{e}(f + b_1))\Bigr)
\widecheck{\Theta}\begin{bmatrix} e + a_1 + a_2 \\ f + b_1 + b_2 \end{bmatrix}(W) \cdot
\widecheck{\Theta}\begin{bmatrix} e + a_1 - a_2 \\ f + b_1 - b_2 \end{bmatrix}(W).$$ -/
theorem matsumotoTheta_gaussian_rel_repaired {g : ℕ}
    (a₁ a₂ b₁ b₂ : Fin g → ImagQuadField 1)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let oneSubOmega : ImagQuadField 1 := 1 - QuadraticAlgebra.omega
    (2 : ℂ) ^ g *
        matsumotoTheta 1 (oneSubOmega • a₁) (oneSubOmega • b₁) W *
        matsumotoTheta 1 (oneSubOmega • a₂) (oneSubOmega • b₂) W =
      ∑ e : gaussianHalfVecQuot g, ∑ f : gaussianHalfVecQuot g,
        Quotient.liftOn' e
          (fun e' ↦ Quotient.liftOn' f
            (fun f' ↦
              Complex.exp (4 * ↑Real.pi * Complex.I *
                  (((∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
                matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i)
                  (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
                matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i)
                  (fun i ↦ f'.1 i + b₁ i - b₂ i) W)
            (fun f₁ f₂ hf ↦ matsumotoRepairedSummand_wellDef_right a₁ a₂ b₁ b₂ W e' f₁ f₂ hf))
          (fun e₁ e₂ he ↦ gaussianHalfVecQuot_liftOn_congr f fun f' ↦
            matsumotoRepairedSummand_wellDef_left a₁ a₂ b₁ b₂ W f' e₁ e₂ he) := by
  dsimp only
  have hd4 : (-(1 : ℤ)) % 4 ≠ 1 := by decide
  set A₀ : Matrix (Fin g) (Fin 2) (ImagQuadField 1) :=
    Matrix.of fun i j ↦ if j = 0 then a₁ i + a₂ i else a₁ i - a₂ i
  set B₀ : Matrix (Fin g) (Fin 2) (ImagQuadField 1) :=
    Matrix.of fun i j ↦ if j = 0 then b₁ i + b₂ i else b₁ i - b₂ i
  have hrel := hermitianThetaChar_riemannRel_literal_one A₀ B₀ matsumotoGaussianT
    (Matrix.PosDef.one (n := Fin 2)) hW
  dsimp only at hrel
  have hQ : (mapImagQuadComplex 1 matsumotoGaussianT.val)ᴴ *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) * mapImagQuadComplex 1 matsumotoGaussianT.val = 1 := by
    rw [Matrix.mul_one, mapImagQuadComplex_conjTranspose, mapImagQuadComplex_mul,
      matsumotoGaussianT_conjTranspose_eq_inv, Units.inv_mul]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hAT : A₀ * (matsumotoGaussianT⁻¹.val)ᴴ =
      Matrix.of fun i j ↦
        if j = 0 then (1 - QuadraticAlgebra.omega) * a₁ i
        else (1 - QuadraticAlgebra.omega) * a₂ i := by
    rw [← matsumotoGaussianT_conjTranspose_eq_inv, Matrix.conjTranspose_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, A₀, matsumotoGaussianT];
        ext <;> simp <;> ring)
  have hBT : B₀ * matsumotoGaussianT.val =
      Matrix.of fun i j ↦
        if j = 0 then (1 - QuadraticAlgebra.omega) * b₁ i
        else (1 - QuadraticAlgebra.omega) * b₂ i := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases j <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, B₀, matsumotoGaussianT];
        ext <;> simp <;> ring)
  set C₀ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I *
      (((2 * (∑ i : Fin g, star (a₁ i) * b₁ i).re +
        2 * (∑ i : Fin g, star (a₂ i) * b₂ i).re : ℚ) : ℂ)))
  have hLHS_rel :
      hermitianThetaChar 1 ((mapImagQuadComplex 1 matsumotoGaussianT.val)ᴴ * 1 *
        mapImagQuadComplex 1 matsumotoGaussianT.val)
        (A₀ * (matsumotoGaussianT⁻¹.val)ᴴ) (B₀ * matsumotoGaussianT.val) W =
      C₀ * (matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
          ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
        matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
          ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W) := by
    rw [hQ, hAT, hBT, hermitianThetaChar_one 1 _ _ hW, Fin.prod_univ_two]
    simp only [Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
    rw [hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4,
      hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4]
    have hre1 : (∑ i : Fin g, star ((1 - QuadraticAlgebra.omega) * a₁ i) *
        ((1 - QuadraticAlgebra.omega) * b₁ i)).re =
        2 * (∑ i : Fin g, star (a₁ i) * b₁ i).re := by
      have halg : (∑ i : Fin g, star ((1 - QuadraticAlgebra.omega) * a₁ i) *
          ((1 - QuadraticAlgebra.omega) * b₁ i)) =
          (2 : ImagQuadField 1) * (∑ i : Fin g, star (a₁ i) * b₁ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ext <;> simp <;> ring
      rw [halg]; simp
    have hre2 : (∑ i : Fin g, star ((1 - QuadraticAlgebra.omega) * a₂ i) *
        ((1 - QuadraticAlgebra.omega) * b₂ i)).re =
        2 * (∑ i : Fin g, star (a₂ i) * b₂ i).re := by
      have halg : (∑ i : Fin g, star ((1 - QuadraticAlgebra.omega) * a₂ i) *
          ((1 - QuadraticAlgebra.omega) * b₂ i)) =
          (2 : ImagQuadField 1) * (∑ i : Fin g, star (a₂ i) * b₂ i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ext <;> simp <;> ring
      rw [halg]; simp
    change Complex.exp _ * matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
        ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
      (Complex.exp _ * matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
        ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W) = _
    rw [hre1, hre2, ← mul_assoc, mul_right_comm (Complex.exp _), ← Complex.exp_add,
      ← mul_assoc C₀]
    congr 2; dsimp only [C₀]; congr 1; push_cast; ring
  have hcard : Fintype.card (thetaGroupG2 1 g 2 matsumotoGaussianT) = 2 ^ g := by
    rw [Fintype.card_congr (thetaGroupG2MatsumotoEquiv g), card_gaussianHalfVecQuot]
  set rhsRep : ℂ := ∑ e : gaussianHalfVecQuot g, ∑ f : gaussianHalfVecQuot g,
    Quotient.liftOn' e
      (fun e' ↦ Quotient.liftOn' f
        (fun f' ↦
          Complex.exp (4 * ↑Real.pi * Complex.I *
              (((∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
            matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i)
              (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
            matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i)
              (fun i ↦ f'.1 i + b₁ i - b₂ i) W)
        (fun f₁ f₂ hf ↦ matsumotoRepairedSummand_wellDef_right a₁ a₂ b₁ b₂ W e' f₁ f₂ hf))
      (fun e₁ e₂ he ↦ gaussianHalfVecQuot_liftOn_congr f fun f' ↦
        matsumotoRepairedSummand_wellDef_left a₁ a₂ b₁ b₂ W f' e₁ e₂ he)
  have hRHS_rel :
      ((Fintype.card (thetaGroupG2 1 g 2 matsumotoGaussianT) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 1 g 2 matsumotoGaussianT, ∑ A : thetaGroupG1 1 g 2 matsumotoGaussianT,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
                      mapImagQuadComplex 1 (hatMat 1 B'.1))).re) *
                  hermitianThetaChar 1 1 (A₀ + A'.1) (B₀ + hatMat 1 B'.1) W)
              (fun A₁ A₂ hA ↦
                riemannSummand_hat_wellDef_left A₀ B₀ 1 W matsumotoGaussianT B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_hat_wellDef_right_one A₀ B₀ 1 W matsumotoGaussianT A' B₁ B₂ hB) =
      ((2 : ℂ) ^ g)⁻¹ * C₀ * rhsRep := by
    dsimp only [rhsRep]
    let term : thetaGroupG2 1 g 2 matsumotoGaussianT →
        thetaGroupG1 1 g 2 matsumotoGaussianT → ℂ :=
      fun X Y ↦ Quotient.liftOn' X
        (fun B' ↦ Quotient.liftOn' Y
          (fun A' ↦
            Complex.exp (-2 * ↑Real.pi * Complex.I *
                ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
                  mapImagQuadComplex 1 (hatMat 1 B'.1))).re) *
              hermitianThetaChar 1 1 (A₀ + A'.1) (B₀ + hatMat 1 B'.1) W)
          (fun A₁ A₂ hA ↦
            riemannSummand_hat_wellDef_left A₀ B₀ 1 W matsumotoGaussianT B' A₁ A₂ hA))
        (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr Y fun A' ↦
          riemannSummand_hat_wellDef_right_one A₀ B₀ 1 W matsumotoGaussianT A' B₁ B₂ hB)
    change ((Fintype.card (thetaGroupG2 1 g 2 matsumotoGaussianT) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 1 g 2 matsumotoGaussianT,
          ∑ A : thetaGroupG1 1 g 2 matsumotoGaussianT, term B A =
      ((2 : ℂ) ^ g)⁻¹ * C₀ *
        ∑ e : gaussianHalfVecQuot g, ∑ f : gaussianHalfVecQuot g,
          Quotient.liftOn' e
            (fun e' ↦ Quotient.liftOn' f
              (fun f' ↦
                Complex.exp (4 * ↑Real.pi * Complex.I *
                    (((∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
                  matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i)
                    (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
                  matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i)
                    (fun i ↦ f'.1 i + b₁ i - b₂ i) W)
              (fun f₁ f₂ hf ↦ matsumotoRepairedSummand_wellDef_right a₁ a₂ b₁ b₂ W e' f₁ f₂ hf))
            (fun e₁ e₂ he ↦ gaussianHalfVecQuot_liftOn_congr f fun f' ↦
              matsumotoRepairedSummand_wellDef_left a₁ a₂ b₁ b₂ W f' e₁ e₂ he)
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_comm,
      mul_assoc (((2 : ℂ) ^ g)⁻¹) C₀]
    refine congrArg (((2 : ℂ) ^ g)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun A ↦ thetaGroupG1MatsumotoEquiv g A)
      (fun e ↦ (thetaGroupG1MatsumotoEquiv g).symm e)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun A _ ↦ (thetaGroupG1MatsumotoEquiv g).symm_apply_apply A)
      (fun e _ ↦ (thetaGroupG1MatsumotoEquiv g).apply_symm_apply e)
      (fun A _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun B ↦ thetaGroupG2MatsumotoEquiv g B)
      (fun f ↦ (thetaGroupG2MatsumotoEquiv g).symm f)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
      (fun B _ ↦ (thetaGroupG2MatsumotoEquiv g).symm_apply_apply B)
      (fun f _ ↦ (thetaGroupG2MatsumotoEquiv g).apply_symm_apply f)
      (fun B _ ↦ ?_)
    set e := thetaGroupG1MatsumotoEquiv g A
    set f := thetaGroupG2MatsumotoEquiv g B
    have hA_eq : A = (thetaGroupG1MatsumotoEquiv g).symm e :=
      ((thetaGroupG1MatsumotoEquiv g).symm_apply_apply A).symm
    have hB_eq : B = (thetaGroupG2MatsumotoEquiv g).symm f :=
      ((thetaGroupG2MatsumotoEquiv g).symm_apply_apply B).symm
    change term B A = C₀ * Quotient.liftOn' e _ _
    rw [congr (congrArg term hB_eq) hA_eq]
    refine gaussianHalfVecQuot_inductionOn
      (motive := fun x ↦ term ((thetaGroupG2MatsumotoEquiv g).symm f)
        ((thetaGroupG1MatsumotoEquiv g).symm x) = C₀ * Quotient.liftOn' x _ _)
      e fun e' ↦ ?_
    change term ((thetaGroupG2MatsumotoEquiv g).symm f)
        ((thetaGroupG1MatsumotoEquiv g).symm (gaussianHalfVecQuotMk g e')) =
      C₀ * Quotient.liftOn' f _ _
    refine gaussianHalfVecQuot_inductionOn
      (motive := fun y ↦ term ((thetaGroupG2MatsumotoEquiv g).symm y)
        ((thetaGroupG1MatsumotoEquiv g).symm (gaussianHalfVecQuotMk g e')) =
        C₀ * Quotient.liftOn' y _ _)
      f fun f' ↦ ?_
    have hsymm1 : (thetaGroupG1MatsumotoEquiv g).symm (gaussianHalfVecQuotMk g e') =
        thetaGroupG1Mk 1 g 2 matsumotoGaussianT
          ⟨Matrix.of fun i (_ : Fin 2) ↦ e'.1 i,
            by
              rw [matsumotoGaussianT_conjTranspose_eq_inv]
              exact (mem_rightMulMatsumotoInv_iff _).mpr
                ⟨e'.2, fun i ↦ by simp [isIntegral_zero]⟩⟩ :=
      rfl
    have hsymm2 : (thetaGroupG2MatsumotoEquiv g).symm (gaussianHalfVecQuotMk g f') =
        thetaGroupG2Mk 1 g 2 matsumotoGaussianT
          ⟨Matrix.of fun i (_ : Fin 2) ↦ f'.1 i,
            (mem_rightMulMatsumotoInv_iff _).mpr ⟨f'.2, fun i ↦ by simp [isIntegral_zero]⟩⟩ :=
      rfl
    rw [hsymm1, hsymm2]
    set M_e : Matrix (Fin g) (Fin 2) (ImagQuadField 1) := Matrix.of fun i (_ : Fin 2) ↦ e'.1 i
    set M_f : Matrix (Fin g) (Fin 2) (ImagQuadField 1) := Matrix.of fun i (_ : Fin 2) ↦ f'.1 i
    change Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
            mapImagQuadComplex 1 (hatMat 1 M_f))).re) *
        hermitianThetaChar 1 1 (A₀ + M_e) (B₀ + hatMat 1 M_f) W =
      C₀ *
        (Complex.exp (4 * ↑Real.pi * Complex.I *
            (((∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ)) *
          matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i)
            (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
          matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i)
            (fun i ↦ f'.1 i + b₁ i - b₂ i) W)
    rw [hatMat_of_mod_four_ne_one hd4 M_f, hermitianThetaChar_one 1 _ _ hW, Fin.prod_univ_two]
    have hcol_a0 : (fun i : Fin g ↦ (A₀ + M_e) i 0) = fun i ↦ e'.1 i + a₁ i + a₂ i :=
      funext fun i ↦ by simp only [Matrix.add_apply, A₀, M_e, Matrix.of_apply, ↓reduceIte]; abel
    have hcol_a1 : (fun i : Fin g ↦ (A₀ + M_e) i 1) = fun i ↦ e'.1 i + a₁ i - a₂ i :=
      funext fun i ↦ by
        simp only [Matrix.add_apply, A₀, M_e, Matrix.of_apply, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, ↓reduceIte]; abel
    have hcol_b0 : (fun i : Fin g ↦ (B₀ + M_f) i 0) = fun i ↦ f'.1 i + b₁ i + b₂ i :=
      funext fun i ↦ by simp only [Matrix.add_apply, B₀, M_f, Matrix.of_apply, ↓reduceIte]; abel
    have hcol_b1 : (fun i : Fin g ↦ (B₀ + M_f) i 1) = fun i ↦ f'.1 i + b₁ i - b₂ i :=
      funext fun i ↦ by
        simp only [Matrix.add_apply, B₀, M_f, Matrix.of_apply, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, ↓reduceIte]; abel
    rw [hcol_a0, hcol_a1, hcol_b0, hcol_b1,
      hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4,
      hermitianThetaVec_eq_exp_mul_matsumotoTheta_of_mod_four_ne_one hd4]
    calc Complex.exp (-2 * ↑Real.pi * Complex.I *
            ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ * mapImagQuadComplex 1 M_f)).re) *
          (Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(∑ i : Fin g, star (e'.1 i + a₁ i + a₂ i) * (f'.1 i + b₁ i + b₂ i)).re) *
            matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i) (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
            (Complex.exp (2 * ↑Real.pi * Complex.I *
                ↑(∑ i : Fin g, star (e'.1 i + a₁ i - a₂ i) * (f'.1 i + b₁ i - b₂ i)).re) *
              matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i) (fun i ↦ f'.1 i + b₁ i - b₂ i) W))
        = (Complex.exp (-2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ * mapImagQuadComplex 1 M_f)).re) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(∑ i : Fin g, star (e'.1 i + a₁ i + a₂ i) * (f'.1 i + b₁ i + b₂ i)).re) *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(∑ i : Fin g, star (e'.1 i + a₁ i - a₂ i) * (f'.1 i + b₁ i - b₂ i)).re)) *
            matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i + a₂ i) (fun i ↦ f'.1 i + b₁ i + b₂ i) W *
            matsumotoTheta 1 (fun i ↦ e'.1 i + a₁ i - a₂ i) (fun i ↦ f'.1 i + b₁ i - b₂ i) W := by
          ring
      _ = _ := by
        rw [← mul_assoc C₀, ← mul_assoc C₀]; congr 2
        dsimp only [C₀]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        simp only [mapImagQuadComplex_def, re_trace_conjTranspose_mul_map_imagQuadToComplex]
        have htr_alg : Matrix.trace (A₀ᴴ * M_f) =
            (2 : ImagQuadField 1) * (∑ i : Fin g, star (a₁ i) * f'.1 i) := by
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.conjTranspose_apply, A₀, M_f, Matrix.of_apply, ↓reduceIte,
            Fin.one_eq_zero_iff, Nat.succ_ne_self]
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [star_add, star_sub]; ring
        have hsum_alg : -(2 : ImagQuadField 1) * (∑ i : Fin g, star (a₁ i) * f'.1 i) +
            (∑ i : Fin g, star (e'.1 i + a₁ i + a₂ i) * (f'.1 i + b₁ i + b₂ i)) +
            (∑ i : Fin g, star (e'.1 i + a₁ i - a₂ i) * (f'.1 i + b₁ i - b₂ i)) =
            (2 : ImagQuadField 1) * (∑ i : Fin g, star (a₁ i) * b₁ i) +
            (2 : ImagQuadField 1) * (∑ i : Fin g, star (a₂ i) * b₂ i) +
            (2 : ImagQuadField 1) * (∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [star_add, star_sub]; ring
        rw [htr_alg]
        have hre := congrArg QuadraticAlgebra.re hsum_alg
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
          QuadraticAlgebra.im_neg, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
          mul_zero, zero_mul, add_zero, neg_zero] at hre
        have hreℂ : ((-2 * (∑ i : Fin g, star (a₁ i) * f'.1 i).re +
            (∑ i : Fin g, star (e'.1 i + a₁ i + a₂ i) * (f'.1 i + b₁ i + b₂ i)).re +
            (∑ i : Fin g, star (e'.1 i + a₁ i - a₂ i) * (f'.1 i + b₁ i - b₂ i)).re : ℚ) : ℂ) =
            ((2 * (∑ i : Fin g, star (a₁ i) * b₁ i).re +
              2 * (∑ i : Fin g, star (a₂ i) * b₂ i).re +
              2 * (∑ i : Fin g, star (e'.1 i) * (f'.1 i + b₁ i)).re : ℚ) : ℂ) :=
          congrArg Rat.cast hre
        simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat] at hreℂ
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
          mul_zero, zero_mul, add_zero]
        push_cast
        linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hreℂ
  rw [hLHS_rel, hRHS_rel] at hrel
  have h2_ne : ((2 : ℂ) ^ g) ≠ 0 := pow_ne_zero g two_ne_zero
  have hC_ne : C₀ ≠ 0 := Complex.exp_ne_zero _
  have hmul := congrArg (fun z : ℂ ↦ (2 : ℂ) ^ g * C₀⁻¹ * z) hrel
  calc (2 : ℂ) ^ g *
        matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
          ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
        matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
          ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W
      = (2 : ℂ) ^ g * C₀⁻¹ *
          (C₀ * (matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
              ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
            matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
              ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W)) := by
        have hassoc : (2 : ℂ) ^ g * C₀⁻¹ *
            (C₀ * (matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
                ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
              matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
                ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W)) =
            (2 : ℂ) ^ g * (C₀⁻¹ * C₀) *
              (matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₁)
                  ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₁) W *
                matsumotoTheta 1 ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • a₂)
                  ((1 - QuadraticAlgebra.omega : ImagQuadField 1) • b₂) W) := by ring
        rw [hassoc, inv_mul_cancel₀ hC_ne, mul_one, mul_assoc]
    _ = (2 : ℂ) ^ g * C₀⁻¹ * (((2 : ℂ) ^ g)⁻¹ * C₀ * rhsRep) := hmul
    _ = rhsRep := by
      calc (2 : ℂ) ^ g * C₀⁻¹ * (((2 : ℂ) ^ g)⁻¹ * C₀ * rhsRep)
          = ((2 : ℂ) ^ g * ((2 : ℂ) ^ g)⁻¹) * (C₀⁻¹ * C₀) * rhsRep := by ring
        _ = rhsRep := by rw [mul_inv_cancel₀ h2_ne, inv_mul_cancel₀ hC_ne, one_mul, one_mul]

/-- **Counterexample to literal Matsumoto relation (`\label{MatRel}`, eq. (2.6))**: at $g = 1$,
$a_1 = a_2 = b_2 = 0$, $b_1 = (1/2)$, $W = i I_1$, the left-hand side of literal eq. (2.6) equals
$2\,\widecheck{\Theta}\bigl[\begin{smallmatrix} 0 \\ 1/2 \end{smallmatrix}\bigr](i)^2 \ne 0$,
whereas the right-hand side vanishes identically by phase cancellation across
$f \in \{0, \frac{1+i}{2}\}$. -/
theorem not_matsumotoTheta_rel_literal :
    let a₁ : Fin 1 → ImagQuadField 1 := 0
    let a₂ : Fin 1 → ImagQuadField 1 := 0
    let b₁ : Fin 1 → ImagQuadField 1 := fun _ ↦ (2 : ImagQuadField 1)⁻¹
    let b₂ : Fin 1 → ImagQuadField 1 := 0
    let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • 1
    let rep : Fin 2 → ImagQuadField 1 := fun k ↦ if k = 0 then 0 else ⟨2⁻¹, 2⁻¹⟩
    (2 : ℂ) ^ (1 : ℕ) *
        matsumotoTheta 1 (a₁ + a₂) (b₁ + b₂) W *
        matsumotoTheta 1 (a₁ - a₂) (b₁ - b₂) W ≠
      ∑ e : Fin 1 → Fin 2, ∑ f : Fin 1 → Fin 2,
        Complex.exp (2 * ↑Real.pi * Complex.I *
            ((((1 + QuadraticAlgebra.omega) *
              ∑ i : Fin 1, (b₁ i + b₂ i) * star (rep (f i))).re : ℚ) : ℂ)) *
          matsumotoTheta 1
            (fun i ↦ rep (e i) + (1 + QuadraticAlgebra.omega) * a₁ i)
            (fun i ↦ rep (f i) + (1 + QuadraticAlgebra.omega) * b₁ i) W *
          matsumotoTheta 1
            (fun i ↦ rep (e i) + (1 + QuadraticAlgebra.omega) * a₂ i)
            (fun i ↦ rep (f i) + (1 + QuadraticAlgebra.omega) * b₂ i) W := by
  dsimp only
  have hd4 : (-(1 : ℤ)) % 4 ≠ 1 := by decide
  set W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • 1
  let rep : Fin 2 → ImagQuadField 1 := fun k ↦ if k = 0 then 0 else ⟨2⁻¹, 2⁻¹⟩
  have hW : W.IsHermitianUpperHalf := Matrix.IsHermitianUpperHalf.I_smul_one
  have hinv2 : (2 : ImagQuadField 1)⁻¹ = ⟨(2 : ℚ)⁻¹, 0⟩ := inv_natCast_imagQuadField 1 2
  have hprod_half : (1 + QuadraticAlgebra.omega : ImagQuadField 1) * (2 : ImagQuadField 1)⁻¹ =
      ⟨2⁻¹, 2⁻¹⟩ := by rw [hinv2]; ext <;> simp
  have hhalf_sum : (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField 1) + ⟨2⁻¹, 2⁻¹⟩ =
      1 + QuadraticAlgebra.omega := by ext <;> simp <;> norm_num
  have hshift_one_plus_ω : ∀ e : Fin 1 → Fin 2,
      matsumotoTheta 1 (fun i ↦ rep (e i))
          (fun _ : Fin 1 ↦ (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField 1) + ⟨2⁻¹, 2⁻¹⟩) W =
        matsumotoTheta 1 (fun i ↦ rep (e i)) 0 W := by
    intro e
    rw [hhalf_sum, matsumotoTheta_def, matsumotoTheta_def]
    refine tsum_congr fun n ↦ ?_
    rw [matsumotoThetaTerm_of_mod_four_ne_one hd4, matsumotoThetaTerm_of_mod_four_ne_one hd4]
    dsimp only
    have hprod_int : IsIntegral ℤ
        (star (n 0 : ImagQuadField 1) * (1 + QuadraticAlgebra.omega)) :=
      (isIntegral_star_iff.mpr (RingOfIntegers.isIntegral_coe (n 0))).mul
        (isIntegral_one.add isIntegral_omega_one)
    obtain ⟨k, m, hm⟩ :=
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta squarefree_one_nat _).mp hprod_int
    have hre_k : (star (n 0 : ImagQuadField 1) * (1 + QuadraticAlgebra.omega)).re = (k : ℚ) := by
      have hre := congrArg QuadraticAlgebra.re hm
      rw [coe_imagQuadDelta_of_mod_four_ne_one squarefree_one_nat hd4] at hre; simpa using hre
    have hunit : Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑(star (fun i ↦ imagQuadToComplex 1 (n i : ImagQuadField 1)) ⬝ᵥ
          fun _ : Fin 1 ↦ imagQuadToComplex 1 (1 + QuadraticAlgebra.omega)).re) = 1 := by
      rw [re_dotProduct_imagQuadToComplex]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hre_k]
      exact exp_two_pi_I_ratCast_int k
    have hzero_lin : (star (fun i ↦ imagQuadToComplex 1 (n i : ImagQuadField 1)) ⬝ᵥ
        fun i : Fin 1 ↦ imagQuadToComplex 1 ((0 : Fin 1 → ImagQuadField 1) i)).re = 0 := by
      simp
    rw [Complex.exp_add, hunit, mul_one, hzero_lin, Complex.ofReal_zero, mul_zero, add_zero]
  have hRHS_zero :
      (∑ e : Fin 1 → Fin 2, ∑ f : Fin 1 → Fin 2,
        Complex.exp (2 * ↑Real.pi * Complex.I *
            ((((1 + QuadraticAlgebra.omega) *
              ∑ i : Fin 1, ((2 : ImagQuadField 1)⁻¹ + (0 : Fin 1 → ImagQuadField 1) i) *
                star (rep (f i))).re : ℚ) : ℂ)) *
          matsumotoTheta 1
            (fun i ↦ rep (e i) + (1 + QuadraticAlgebra.omega) * (0 : Fin 1 → ImagQuadField 1) i)
            (fun i ↦ rep (f i) + (1 + QuadraticAlgebra.omega) * (2 : ImagQuadField 1)⁻¹) W *
          matsumotoTheta 1
            (fun i ↦ rep (e i) + (1 + QuadraticAlgebra.omega) * (0 : Fin 1 → ImagQuadField 1) i)
            (fun i ↦ rep (f i) + (1 + QuadraticAlgebra.omega) * (0 : Fin 1 → ImagQuadField 1) i)
            W) =
      0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    have hrep0 : rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0 0) = 0 := rfl
    have hrep1 : rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1 0) = ⟨2⁻¹, 2⁻¹⟩ := rfl
    have hrep0_i : ∀ i : Fin 1, rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0 i) = 0 :=
      fun i ↦ by rw [Fin.eq_zero i]; exact hrep0
    have hrep1_i : ∀ i : Fin 1, rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1 i) = ⟨2⁻¹, 2⁻¹⟩ :=
      fun i ↦ by rw [Fin.eq_zero i]; exact hrep1
    have hvec0 : (fun i : Fin 1 ↦ rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 0 i)) = 0 :=
      funext hrep0_i
    have hvec1 : (fun i : Fin 1 ↦ rep ((Equiv.funUnique (Fin 1) (Fin 2)).symm 1 i)) =
        fun _ ↦ ⟨2⁻¹, 2⁻¹⟩ :=
      funext hrep1_i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
      mul_zero, zero_add, add_zero, hrep0_i, hrep1_i, hprod_half]
    have hre0 : ((1 + QuadraticAlgebra.omega : ImagQuadField 1) *
        ((2 : ImagQuadField 1)⁻¹ * star 0)).re = 0 := by simp
    have hre1 : ((1 + QuadraticAlgebra.omega : ImagQuadField 1) *
        ((2 : ImagQuadField 1)⁻¹ * star (⟨2⁻¹, 2⁻¹⟩ : ImagQuadField 1))).re = 2⁻¹ := by
      rw [hinv2]
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
        QuadraticAlgebra.im_add, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star]; norm_num
    have hzero_fun : (fun _ : Fin 1 ↦ (0 : ImagQuadField 1)) = 0 := rfl
    rw [hre0, hre1, hzero_fun, hshift_one_plus_ω e]
    have hexp0 : Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℚ) : ℂ)) = 1 := by simp
    have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * ((2⁻¹ : ℚ) : ℂ)) = -1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((2⁻¹ : ℚ) : ℂ) =
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [hexp0, hexp1]; ring
  rw [hRHS_zero]
  simp only [add_zero, sub_zero, pow_one]
  set θ : ℂ := matsumotoTheta 1 0 (fun _ : Fin 1 ↦ (2 : ImagQuadField 1)⁻¹) W
  suffices hθ_pos : 0 < θ.re by
    have hθ_ne : θ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hθ_pos; exact lt_irrefl 0 hθ_pos
    exact mul_ne_zero (mul_ne_zero two_ne_zero hθ_ne) hθ_ne
  let coordEquiv := finOneRingOfIntegersEquiv 1 squarefree_one_nat
  have hcoord : ∀ p : ℤ × ℤ,
      ((coordEquiv.symm p 0 : 𝓞 (ImagQuadField 1)) : ImagQuadField 1) = ⟨(p.1 : ℚ), (p.2 : ℚ)⟩ :=
    finOneRingOfIntegersEquiv_symm_apply squarefree_one_nat hd4
  have hθ_re : θ.re =
      ∑' p : ℤ × ℤ, ((-1 : ℝ) ^ p.1 * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2)) *
        Real.exp (-Real.pi * (p.2 : ℝ) ^ 2) := by
    have hsum := summable_matsumotoThetaTerm 1 0 (fun _ : Fin 1 ↦ (2 : ImagQuadField 1)⁻¹) hW
    dsimp only [θ]; rw [matsumotoTheta_def]
    change Complex.reCLM (∑' n, matsumotoThetaTerm 1 0
      (fun _ : Fin 1 ↦ (2 : ImagQuadField 1)⁻¹) W n) = _
    rw [Complex.reCLM.map_tsum hsum, ← Equiv.tsum_eq coordEquiv.symm]
    refine tsum_congr fun p ↦ ?_
    change (matsumotoThetaTerm 1 0 (fun _ : Fin 1 ↦ (2 : ImagQuadField 1)⁻¹) W
      (coordEquiv.symm p)).re = _
    rw [matsumotoThetaTerm_of_mod_four_ne_one hd4]; dsimp only
    have hquad : ↑Real.pi * Complex.I *
        (star (fun i : Fin 1 ↦ imagQuadToComplex 1
          ((coordEquiv.symm p) i : ImagQuadField 1)) ⬝ᵥ
          (W *ᵥ fun i : Fin 1 ↦ imagQuadToComplex 1
            ((coordEquiv.symm p) i : ImagQuadField 1))) =
        -↑Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) := by
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Pi.star_apply, mulVec, W, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        hcoord, imagQuadToComplex_apply]
      have hsqrt1 : ((Real.sqrt ((1 : ℕ) : ℝ) : ℂ)) = 1 := by simp
      rw [hsqrt1, one_mul, mul_one]; push_cast
      have hnorm := star_mul_I_mul_ofReal_add_mul_I (p.1 : ℝ) (p.2 : ℝ)
      push_cast at hnorm
      rw [hnorm, ← mul_assoc, mul_assoc (Real.pi : ℂ) Complex.I Complex.I, Complex.I_mul_I]
      ring
    have hlin_re :
        (star (fun i : Fin 1 ↦
            imagQuadToComplex 1 ((coordEquiv.symm p) i : ImagQuadField 1)) ⬝ᵥ
          fun _ : Fin 1 ↦ imagQuadToComplex 1 ((2 : ImagQuadField 1)⁻¹)).re =
          (p.1 : ℝ) * 2⁻¹ := by
      rw [re_dotProduct_imagQuadToComplex]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcoord, hinv2,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star]
      push_cast; ring
    have hlin : Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑(star (fun i : Fin 1 ↦ imagQuadToComplex 1
          ((coordEquiv.symm p) i : ImagQuadField 1)) ⬝ᵥ
          fun _ : Fin 1 ↦ imagQuadToComplex 1 ((2 : ImagQuadField 1)⁻¹)).re) =
        (-1 : ℂ) ^ p.1 := by
      rw [hlin_re]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p.1 : ℝ) * 2⁻¹ : ℝ) : ℂ) =
          (p.1 : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
      rw [harg, exp_int_mul_pi_mul_I]
    simp only [Pi.zero_apply, add_zero]
    rw [Complex.exp_add, hquad, hlin]
    have hreal_exp : Complex.exp (-↑Real.pi * ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) =
        ↑(Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hpow_coe : ((-1 : ℂ) ^ p.1) = ↑((-1 : ℝ) ^ p.1) := by push_cast; rfl
    rw [hreal_exp, hpow_coe, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm, mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  have hsum_all : Summable fun p : ℤ × ℤ ↦
      ((-1 : ℝ) ^ p.1 * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2)) *
        Real.exp (-Real.pi * (p.2 : ℝ) ^ 2) := by
    have hsum := (coordEquiv.symm.summable_iff).mpr
      (summable_norm_matsumotoThetaTerm 1 0 (fun _ : Fin 1 ↦ (2 : ImagQuadField 1)⁻¹) hW)
    refine Summable.of_norm (hsum.congr fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [matsumotoThetaTerm_of_mod_four_ne_one hd4, Complex.norm_exp, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1
    simp only [Pi.zero_apply, add_zero, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, mulVec, W, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, hcoord, imagQuadToComplex_apply]
    have hsqrt1 : ((Real.sqrt ((1 : ℕ) : ℝ) : ℂ)) = 1 := by simp
    rw [hsqrt1, one_mul, mul_one]; push_cast
    have hnorm := star_mul_I_mul_ofReal_add_mul_I (p.1 : ℝ) (p.2 : ℝ)
    push_cast at hnorm
    rw [hnorm, ← mul_assoc, mul_assoc (Real.pi : ℂ) Complex.I Complex.I, Complex.I_mul_I]
    simp [sq]; ring
  have hinj1 : Function.Injective (fun a : ℤ ↦ (a, (0 : ℤ))) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun b : ℤ ↦ ((0 : ℤ), b)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hsum_a : Summable fun a : ℤ ↦ (-1 : ℝ) ^ a * Real.exp (-Real.pi * (a : ℝ) ^ 2) := by
    have h1 := hsum_all.comp_injective hinj1
    dsimp only [Function.comp_def] at h1; simpa using h1
  have hsum_b : Summable fun b : ℤ ↦ Real.exp (-Real.pi * (b : ℝ) ^ 2) := by
    have h2 := hsum_all.comp_injective hinj2
    dsimp only [Function.comp_def] at h2; simpa using h2
  rw [hθ_re, ← tsum_mul_tsum_of_summable_norm hsum_a.norm hsum_b.norm]
  refine mul_pos ?_ (hsum_b.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _))
  let f : ℤ → ℝ := fun a ↦ (-1 : ℝ) ^ a * Real.exp (-Real.pi * (a : ℝ) ^ 2)
  change 0 < ∑' a : ℤ, f a
  have hsum_nat : Summable fun n : ℕ ↦ f (n : ℤ) := hsum_a.comp_injective Nat.cast_injective
  have hneg_inj : Function.Injective (fun n : ℕ ↦ (Int.negSucc n)) := fun _ _ h ↦
    Int.negSucc.inj h
  have hsum_neg : Summable fun n : ℕ ↦ f (Int.negSucc n) := hsum_a.comp_injective hneg_inj
  rw [← Equiv.tsum_eq Equiv.intEquivNatSumNat.symm, hsum_nat.tsum_sum hsum_neg]
  have heven_f : ∀ n : ℕ, f (Int.negSucc n) = f ((n + 1 : ℕ) : ℤ) := fun n ↦ by
    dsimp only [f]
    rw [zpow_negSucc, zpow_natCast, Int.cast_negSucc]
    rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> simp [h] <;> ring
  have hsum_split : (∑' i : ℕ, f (Equiv.intEquivNatSumNat.symm (Sum.inl i))) +
      (∑' i : ℕ, f (Equiv.intEquivNatSumNat.symm (Sum.inr i))) =
      (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    congr 1
    exact tsum_congr heven_f
  rw [hsum_split]
  have hsum_succ : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ) :=
    hsum_nat.comp_injective (add_left_injective 1)
  rw [hsum_nat.tsum_eq_zero_add]
  have hf0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f]
  have hf1 : f ((1 : ℕ) : ℤ) = -Real.exp (-Real.pi) := by simp [f]
  rw [hsum_succ.tsum_eq_zero_add, hf0, hf1]
  have hsum_shift2 : Summable fun n : ℕ ↦ f ((n + 2 : ℕ) : ℤ) :=
    hsum_nat.comp_injective (add_left_injective 2)
  have htail_nonneg : 0 ≤ ∑' n : ℕ, f ((n + 2 : ℕ) : ℤ) := by
    have hodd_inj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) :=
      (add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)
    have heven_s : Summable (fun m : ℕ ↦ f ((2 * m + 2 : ℕ) : ℤ)) :=
      hsum_shift2.comp_injective (mul_right_injective₀ two_ne_zero)
    have hodd_s : Summable (fun m : ℕ ↦ f ((2 * m + 1 + 2 : ℕ) : ℤ)) :=
      hsum_shift2.comp_injective hodd_inj
    have hsplit : (∑' n : ℕ, f ((n + 2 : ℕ) : ℤ)) =
        ∑' m : ℕ, (f ((2 * m + 2 : ℕ) : ℤ) + f ((2 * m + 1 + 2 : ℕ) : ℤ)) :=
      (_root_.tsum_even_add_odd heven_s hodd_s).symm.trans (heven_s.tsum_add hodd_s).symm
    rw [hsplit]
    refine tsum_nonneg fun m ↦ ?_
    dsimp only [f]
    have hpow_even : (-1 : ℝ) ^ ((2 * m + 2 : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast]; exact Even.neg_one_pow ⟨m + 1, by ring⟩
    have hpow_odd : (-1 : ℝ) ^ ((2 * m + 1 + 2 : ℕ) : ℤ) = -1 := by
      rw [zpow_natCast]; exact Odd.neg_one_pow ⟨m + 1, by ring⟩
    rw [hpow_even, hpow_odd, one_mul, neg_one_mul, ← sub_eq_add_neg, sub_nonneg]
    refine Real.exp_le_exp.mpr ?_
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hπ : 0 ≤ Real.pi := Real.pi_pos.le
    have hsq : (((2 * m + 2 : ℕ) : ℤ) : ℝ) ^ 2 ≤ (((2 * m + 1 + 2 : ℕ) : ℤ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    nlinarith
  have hexp_lt : Real.exp (-Real.pi) < 2⁻¹ := by
    rw [Real.exp_neg]
    have h2lt : (2 : ℝ) < Real.exp Real.pi := by
      linarith [Real.add_one_lt_exp Real.pi_ne_zero, Real.two_le_pi]
    exact (inv_lt_inv₀ (Real.exp_pos _) zero_lt_two).mpr h2lt
  linarith

end MatsumotoRelation

end Papers.arxiv_2301_09243

end
