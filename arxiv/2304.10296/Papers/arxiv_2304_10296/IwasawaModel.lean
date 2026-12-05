module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.TripleMassey
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2304_10296.ExteriorCDGA

import Mathlib.Algebra.DirectSum.Basic

/-!
# Real and Complex Models of the Iwasawa Manifold (Section 2)

This module formalizes the minimal commutative differential graded algebra models of the Iwasawa
manifold and the product of two Heisenberg manifolds from Section 2 of Milivojevic
(`arXiv:2304.10296`):

1. **Real minimal model of the Iwasawa manifold (`iwasawaCDGA`)**:
   $A = (\Lambda(\eta_1, \dots, \eta_6), d\eta_1 = \dots = d\eta_4 = 0,
   d\eta_5 = \eta_1\eta_3 - \eta_2\eta_4, d\eta_6 = \eta_2\eta_3 + \eta_1\eta_4)$ over $\mathbb{R}$.
2. **Lemma 2.1 (`iwasawa_H1_cup_eq_zero_imp_smul`)**:
   If $z_1, z_2 \in H^1(A)$ are non-zero cohomology classes satisfying $z_1 z_2 = 0$, then
   $z_2 = c z_1$ for some $c \in \mathbb{R}$.
3. **Corollary 2.2 (`iwasawa_masseyTrivial_of_deg_one`)**:
   Every real $n$-fold Massey product $\langle z_1, \dots, z_n \rangle$ ($n \ge 3$) of classes
   $z_i \in H^1(A)$ is trivial.
4. **Complexification (`iwasawaComplex_tripleMassey_not_trivial`)**:
   Over $\mathbb{C}$, the complexified model $A \otimes_{\mathbb{R}} \mathbb{C}$ carries the
   non-trivial triple Massey product $\langle [\phi_1], [\phi_1], [\phi_2] \rangle$, where
   $\phi_j = \eta_{2j-1} + i\eta_{2j}$.
5. **Remark 2.3 (`iwasawa_remark_higher_degree_massey`)**:
   The higher-degree real triple Massey product $\langle [\eta_1], [\eta_3\eta_4], [\eta_2] \rangle$
   landing in $H^3(A)$ is well-defined and non-trivial.
6. **Example 2.7 (`heisenbergProd_complex_equiv_iwasawa`,
   `heisenbergProd_not_hasDGQuasiIsoZigZag_iwasawa`)**:
   The real minimal model $C = (\Lambda(x_1,x_2,x_3,y_1,y_2,y_3), dx_3 = x_1x_2, dy_3 = y_1y_2)$
   of $H \times H$ has complexification isomorphic to $A \otimes_{\mathbb{R}} \mathbb{C}$, yet
   $A$ and $C$ are not connected by any zig-zag of real CDGA quasi-isomorphisms.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

/-! ### Real minimal CDGA model of the Iwasawa manifold -/

section IwasawaModel

/-- The `i`-th degree-1 generator `η_{i+1}` (`0 ≤ i < 6`) of the Iwasawa CDGA over `ℝ`. -/
noncomputable def iwasawaGen (i : Fin 6) : ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  extGen ℝ 6 i

/-- Unfolding lemma for `iwasawaGen`. -/
theorem iwasawaGen_def (i : Fin 6) :
    iwasawaGen i = extGen ℝ 6 i :=
  rfl

/-- Generator differentials for the real minimal model of the Iwasawa manifold:
`dη₁ = dη₂ = dη₃ = dη₄ = 0`, `dη₅ = η₁η₃ - η₂η₄`, `dη₆ = η₂η₃ + η₁η₄`. -/
noncomputable def iwasawaDGen : Fin 6 → ExteriorAlgebra ℝ (Fin 6 → ℝ)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => iwasawaGen 0 * iwasawaGen 2 - iwasawaGen 1 * iwasawaGen 3
  | ⟨5, _⟩ => iwasawaGen 1 * iwasawaGen 2 + iwasawaGen 0 * iwasawaGen 3

@[simp] theorem iwasawaDGen_zero : iwasawaDGen 0 = 0 := rfl
@[simp] theorem iwasawaDGen_one : iwasawaDGen 1 = 0 := rfl
@[simp] theorem iwasawaDGen_two : iwasawaDGen 2 = 0 := rfl
@[simp] theorem iwasawaDGen_three : iwasawaDGen 3 = 0 := rfl
@[simp] theorem iwasawaDGen_four :
    iwasawaDGen 4 = iwasawaGen 0 * iwasawaGen 2 - iwasawaGen 1 * iwasawaGen 3 := rfl
@[simp] theorem iwasawaDGen_five :
    iwasawaDGen 5 = iwasawaGen 1 * iwasawaGen 2 + iwasawaGen 0 * iwasawaGen 3 := rfl
@[simp] theorem iwasawaDGen_mk_zero : iwasawaDGen ⟨0, by decide⟩ = 0 := rfl
@[simp] theorem iwasawaDGen_mk_one : iwasawaDGen ⟨1, by decide⟩ = 0 := rfl
@[simp] theorem iwasawaDGen_mk_two : iwasawaDGen ⟨2, by decide⟩ = 0 := rfl
@[simp] theorem iwasawaDGen_mk_three : iwasawaDGen ⟨3, by decide⟩ = 0 := rfl
@[simp] theorem iwasawaDGen_mk_four :
    iwasawaDGen ⟨4, by decide⟩ = iwasawaGen 0 * iwasawaGen 2 - iwasawaGen 1 * iwasawaGen 3 := rfl
@[simp] theorem iwasawaDGen_mk_five :
    iwasawaDGen ⟨5, by decide⟩ = iwasawaGen 1 * iwasawaGen 2 + iwasawaGen 0 * iwasawaGen 3 := rfl

private lemma extGen_mul_mem_two (K : Type*) [CommRing K] (m : ℕ) (i j : Fin m) :
    extGen K m i * extGen K m j ∈ degOneGrading K m 2 := by
  have h := SetLike.mul_mem_graded (extGen_mem_one K m i) (extGen_mem_one K m j)
  simpa only [show (1 : ℤ) + 1 = 2 by decide] using h

theorem iwasawaDGen_mem (i : Fin 6) : iwasawaDGen i ∈ degOneGrading ℝ 6 2 := by
  fin_cases i
  · exact zero_mem _
  · exact zero_mem _
  · exact zero_mem _
  · exact zero_mem _
  · exact sub_mem (extGen_mul_mem_two ℝ 6 0 2) (extGen_mul_mem_two ℝ 6 1 3)
  · exact add_mem (extGen_mul_mem_two ℝ 6 1 2) (extGen_mul_mem_two ℝ 6 0 3)

/-- The differential `d` on the real minimal model `A` of the Iwasawa manifold. -/
noncomputable def iwasawaDiff :
    ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem

/-- Unfolding lemma for `iwasawaDiff`. -/
theorem iwasawaDiff_def :
    iwasawaDiff = degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem :=
  rfl

@[simp]
theorem iwasawaDiff_gen (i : Fin 6) : iwasawaDiff (iwasawaGen i) = iwasawaDGen i :=
  degOneExteriorDiff_extGen ℝ 6 iwasawaDGen iwasawaDGen_mem i

theorem iwasawaDGen_sq (i : Fin 6) : iwasawaDiff (iwasawaDGen i) = 0 := by
  have h0123 : ∀ r : Fin 6, r.val < 4 → iwasawaDiff (iwasawaGen r) = 0 := by
    intro r hr
    fin_cases r <;> simp at hr <;> simp [iwasawaDGen]
  have hprod : ∀ r s : Fin 6, r.val < 4 → s.val < 4 →
      iwasawaDiff (iwasawaGen r * iwasawaGen s) = 0 := by
    intro r s hr hs
    change degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem
      (extGen ℝ 6 r * extGen ℝ 6 s) = 0
    rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem
      (extGen_mem_one ℝ 6 r)]
    change iwasawaDiff (iwasawaGen r) * iwasawaGen s +
      (1 : ℤ).negOnePow • (iwasawaGen r * iwasawaDiff (iwasawaGen s)) = 0
    rw [h0123 r hr, h0123 s hs, zero_mul, mul_zero, smul_zero, add_zero]
  fin_cases i
  · simp [iwasawaDGen]
  · simp [iwasawaDGen]
  · simp [iwasawaDGen]
  · simp [iwasawaDGen]
  · simp [iwasawaDGen, map_sub, hprod]
  · simp [iwasawaDGen, map_add, hprod]

/-- The real minimal CDGA model `A` of the Iwasawa manifold (`arXiv:2304.10296`, Section 2). -/
theorem iwasawaCDGA :
    TauCeti.IsCommDGAlgebra (degOneGrading ℝ 6) iwasawaDiff :=
  isCommDGAlgebra_degOneExterior ℝ 6 iwasawaDGen iwasawaDGen_mem iwasawaDGen_sq

private lemma degOneGrading_zero_eq_range_algebraMap (K : Type*) [CommRing K] (m : ℕ) :
    degOneGrading K m 0 =
      LinearMap.range (Algebra.linearMap K (ExteriorAlgebra K (Fin m → K))) := by
  rw [degOneGrading_of_nonneg K m le_rfl]
  simp [Submodule.one_eq_range]

private lemma degOneGrading_one_eq_span_extGen (K : Type*) [CommRing K] (m : ℕ) :
    degOneGrading K m 1 = Submodule.span K (Set.range (extGen K m)) := by
  simp only [degOneGrading_of_nonneg K m (by decide : (0 : ℤ) ≤ 1),
    show (1 : ℤ).toNat = 1 by decide, pow_one,
    LinearMap.range_eq_map, ← (Pi.basisFun K (Fin m)).span_eq, Submodule.map_span]
  congr 1
  ext x
  simp [extGen_def]

private lemma mem_degOneGrading_one_iff_sum (K : Type*) [CommRing K] (m : ℕ)
    (x : ExteriorAlgebra K (Fin m → K)) :
    x ∈ degOneGrading K m 1 ↔ ∃ c : Fin m → K, x = ∑ i : Fin m, c i • extGen K m i := by
  rw [degOneGrading_one_eq_span_extGen, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun i ↦ f i, by simp [Finsupp.sum_fintype]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨Finsupp.equivFunOnFinite.symm c, by simp [Finsupp.sum_fintype]⟩

private lemma extGen_linearIndependent (K : Type*) [CommRing K] (m : ℕ) :
    LinearIndependent K (extGen K m) := by
  have h : extGen K m = (stdExteriorBasis K m) ∘ (fun i : Fin m ↦ ({i} : Finset (Fin m))) := by
    ext i
    simp
  rw [h]
  exact (stdExteriorBasis K m).linearIndependent.comp _ Finset.singleton_injective

private lemma stdExteriorBasis_pair_linearIndependent (K : Type*) [CommRing K] (m : ℕ) :
    LinearIndependent K (fun p : { p : Fin m × Fin m // p.1 < p.2 } ↦
      stdExteriorBasis K m {p.1.1, p.1.2}) := by
  refine (stdExteriorBasis K m).linearIndependent.comp _ ?_
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
  dsimp only at h₁ h₂ heq
  have hi₁ : i₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by
    have hmem : i₁ ∈ ({i₁, j₁} : Finset (Fin m)) := Finset.mem_insert_self i₁ {j₁}
    rwa [heq] at hmem
  have hj₁ : j₁ ∈ ({i₂, j₂} : Finset (Fin m)) := by
    have hmem : j₁ ∈ ({i₁, j₁} : Finset (Fin m)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rwa [heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁ hj₁
  ext <;> dsimp only <;>
    rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl <;>
    first | rfl | omega

private lemma iwasawaDiff_sum_gen (c : Fin 6 → ℝ) :
    iwasawaDiff (∑ i : Fin 6, c i • iwasawaGen i) =
      c 4 • (stdExteriorBasis ℝ 6 {0, 2} - stdExteriorBasis ℝ 6 {1, 3}) +
      c 5 • (stdExteriorBasis ℝ 6 {1, 2} + stdExteriorBasis ℝ 6 {0, 3}) := by
  rw [Fin.sum_univ_six]
  simp only [map_add, map_smul, iwasawaDiff_gen, iwasawaDGen]
  have h02 : iwasawaGen 0 * iwasawaGen 2 = stdExteriorBasis ℝ 6 {0, 2} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2)
  have h13 : iwasawaGen 1 * iwasawaGen 3 = stdExteriorBasis ℝ 6 {1, 3} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3)
  have h12 : iwasawaGen 1 * iwasawaGen 2 = stdExteriorBasis ℝ 6 {1, 2} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2)
  have h03 : iwasawaGen 0 * iwasawaGen 3 = stdExteriorBasis ℝ 6 {0, 3} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3)
  rw [h02, h13, h12, h03]
  simp only [smul_zero, zero_add]

/-- `iwasawaDiff` vanishes on degree-`0` elements. -/
lemma iwasawaDiff_eq_zero_on_zero {x : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
    (hx : x ∈ degOneGrading ℝ 6 0) : iwasawaDiff x = 0 := by
  rw [degOneGrading_zero_eq_range_algebraMap] at hx
  obtain ⟨c, rfl⟩ := hx
  dsimp [iwasawaDiff]
  exact degOneExteriorDiff_algebraMap ℝ 6 iwasawaDGen iwasawaDGen_mem c

private lemma exists_homog_cocycle_rep_dg {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 d) {p : ℤ} {z : hA.Cohomology}
    (hz : z ∈ hA.cohomologyGrading p) :
    ∃ a ∈ 𝒜 p, ∃ ha : d a = 0,
      Ideal.Quotient.mk hA.boundaries.asIdeal ⟨a, hA.mem_cycles.mpr ha⟩ = z := by
  obtain ⟨c, hc_mem, hcl⟩ := hA.mem_cohomologyGrading.mp hz
  exact ⟨c.1, hc_mem, hA.mem_cycles.mp c.2, hcl⟩

private lemma iwasawa_H1_rep_exists (z : iwasawaCDGA.1.Cohomology)
    (hz : z ∈ iwasawaCDGA.1.cohomologyGrading 1) :
    ∃ (α₁ α₂ α₃ α₄ : ℝ),
      let a := α₁ • iwasawaGen 0 + α₂ • iwasawaGen 1 + α₃ • iwasawaGen 2 + α₄ • iwasawaGen 3
      ∃ _ha_mem : a ∈ degOneGrading ℝ 6 1, ∃ ha_d : iwasawaDiff a = 0,
        Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
          ⟨a, iwasawaCDGA.1.mem_cycles.mpr ha_d⟩ = z := by
  obtain ⟨a, ha_mem, ha_d, hcl⟩ := exists_homog_cocycle_rep_dg iwasawaCDGA.1 hz
  obtain ⟨c, rfl⟩ := (mem_degOneGrading_one_iff_sum ℝ 6 a).mp ha_mem
  have hd0 : iwasawaDiff (∑ i : Fin 6, c i • iwasawaGen i) = 0 := ha_d
  rw [iwasawaDiff_sum_gen] at hd0
  have hc4 : c 4 = 0 := by
    have hcoord := congrArg ((stdExteriorBasis ℝ 6).repr · {0, 2}) hd0
    simp only [map_add, map_sub, map_smul, map_zero, Module.Basis.repr_self] at hcoord
    simpa [show ({1, 3} : Finset (Fin 6)) ≠ {0, 2} by decide,
      show ({1, 2} : Finset (Fin 6)) ≠ {0, 2} by decide,
      show ({0, 3} : Finset (Fin 6)) ≠ {0, 2} by decide] using hcoord
  have hc5 : c 5 = 0 := by
    have hcoord := congrArg ((stdExteriorBasis ℝ 6).repr · {1, 2}) hd0
    simp only [map_add, map_sub, map_smul, map_zero, Module.Basis.repr_self] at hcoord
    simpa [show ({0, 2} : Finset (Fin 6)) ≠ {1, 2} by decide,
      show ({1, 3} : Finset (Fin 6)) ≠ {1, 2} by decide,
      show ({0, 3} : Finset (Fin 6)) ≠ {1, 2} by decide] using hcoord
  have heq : ∑ i : Fin 6, c i • iwasawaGen i =
      c 0 • iwasawaGen 0 + c 1 • iwasawaGen 1 + c 2 • iwasawaGen 2 + c 3 • iwasawaGen 3 := by
    rw [Fin.sum_univ_six, hc4, hc5]
    simp [add_assoc]
  refine ⟨c 0, c 1, c 2, c 3, ?_, ?_, ?_⟩
  · rw [← heq]; exact ha_mem
  · rw [← heq]; exact ha_d
  · rw [← hcl]; congr 1; exact Subtype.ext heq.symm

private lemma four_gen_mul_four_gen (α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℝ) :
    (α₁ • iwasawaGen 0 + α₂ • iwasawaGen 1 + α₃ • iwasawaGen 2 + α₄ • iwasawaGen 3) *
      (β₁ • iwasawaGen 0 + β₂ • iwasawaGen 1 + β₃ • iwasawaGen 2 + β₄ • iwasawaGen 3) =
    (α₁ * β₂ - α₂ * β₁) • stdExteriorBasis ℝ 6 {0, 1} +
    (α₁ * β₃ - α₃ * β₁) • stdExteriorBasis ℝ 6 {0, 2} +
    (α₁ * β₄ - α₄ * β₁) • stdExteriorBasis ℝ 6 {0, 3} +
    (α₂ * β₃ - α₃ * β₂) • stdExteriorBasis ℝ 6 {1, 2} +
    (α₂ * β₄ - α₄ * β₂) • stdExteriorBasis ℝ 6 {1, 3} +
    (α₃ * β₄ - α₄ * β₃) • stdExteriorBasis ℝ 6 {2, 3} := by
  have hsq : ∀ i : Fin 6, iwasawaGen i * iwasawaGen i = 0 := extGen_mul_self ℝ 6
  have h01 : iwasawaGen 0 * iwasawaGen 1 = stdExteriorBasis ℝ 6 {0, 1} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1)
  have h02 : iwasawaGen 0 * iwasawaGen 2 = stdExteriorBasis ℝ 6 {0, 2} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2)
  have h03 : iwasawaGen 0 * iwasawaGen 3 = stdExteriorBasis ℝ 6 {0, 3} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3)
  have h12 : iwasawaGen 1 * iwasawaGen 2 = stdExteriorBasis ℝ 6 {1, 2} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2)
  have h13 : iwasawaGen 1 * iwasawaGen 3 = stdExteriorBasis ℝ 6 {1, 3} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3)
  have h23 : iwasawaGen 2 * iwasawaGen 3 = stdExteriorBasis ℝ 6 {2, 3} :=
    extGen_mul_extGen_of_lt ℝ 6 (by decide : (2 : Fin 6) < 3)
  have h10 : iwasawaGen 1 * iwasawaGen 0 = -stdExteriorBasis ℝ 6 {0, 1} := by
    rw [show iwasawaGen 1 * iwasawaGen 0 = -(iwasawaGen 0 * iwasawaGen 1) from
      extGen_mul_swap ℝ 6 1 0, h01]
  have h20 : iwasawaGen 2 * iwasawaGen 0 = -stdExteriorBasis ℝ 6 {0, 2} := by
    rw [show iwasawaGen 2 * iwasawaGen 0 = -(iwasawaGen 0 * iwasawaGen 2) from
      extGen_mul_swap ℝ 6 2 0, h02]
  have h30 : iwasawaGen 3 * iwasawaGen 0 = -stdExteriorBasis ℝ 6 {0, 3} := by
    rw [show iwasawaGen 3 * iwasawaGen 0 = -(iwasawaGen 0 * iwasawaGen 3) from
      extGen_mul_swap ℝ 6 3 0, h03]
  have h21 : iwasawaGen 2 * iwasawaGen 1 = -stdExteriorBasis ℝ 6 {1, 2} := by
    rw [show iwasawaGen 2 * iwasawaGen 1 = -(iwasawaGen 1 * iwasawaGen 2) from
      extGen_mul_swap ℝ 6 2 1, h12]
  have h31 : iwasawaGen 3 * iwasawaGen 1 = -stdExteriorBasis ℝ 6 {1, 3} := by
    rw [show iwasawaGen 3 * iwasawaGen 1 = -(iwasawaGen 1 * iwasawaGen 3) from
      extGen_mul_swap ℝ 6 3 1, h13]
  have h32 : iwasawaGen 3 * iwasawaGen 2 = -stdExteriorBasis ℝ 6 {2, 3} := by
    rw [show iwasawaGen 3 * iwasawaGen 2 = -(iwasawaGen 2 * iwasawaGen 3) from
      extGen_mul_swap ℝ 6 3 2, h23]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hsq, h01, h02, h03, h12, h13, h23, h10, h20, h30, h21, h31, h32,
    smul_zero, smul_neg, zero_add, add_zero]
  module

lemma exists_homog_preimage_of_mem_range {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : TauCeti.IsDGAlgebra 𝒜 d)
    (n : ℤ) {x : A} (hx : x ∈ 𝒜 n) (hr : x ∈ LinearMap.range d) :
    ∃ y ∈ 𝒜 (n - 1), d y = x := by
  obtain ⟨y_raw, hy_raw⟩ := hr
  let y : A := GradedRing.proj 𝒜 (n - 1) y_raw
  refine ⟨y, (DirectSum.decompose 𝒜 y_raw (n - 1)).2, ?_⟩
  have hcomm : GradedRing.proj 𝒜 n (d y_raw) = d y := by
    classical
    have hy_eq : y_raw = ∑ k ∈ (DirectSum.decompose 𝒜 y_raw).support,
        (DirectSum.decompose 𝒜 y_raw k).1 :=
      (DirectSum.sum_support_decompose 𝒜 y_raw).symm
    conv_lhs => rw [hy_eq]
    change ((DirectSum.component R ℤ (fun p ↦ ↥(𝒜 p)) n)
      (DirectSum.decomposeAlgEquiv 𝒜 (d (∑ k ∈ (DirectSum.decompose 𝒜 y_raw).support,
        (DirectSum.decompose 𝒜 y_raw k).1))) : A) = d y
    rw [map_sum, map_sum, map_sum, Submodule.coe_sum]
    by_cases hmem : n - 1 ∈ (DirectSum.decompose 𝒜 y_raw).support
    · rw [Finset.sum_eq_single (n - 1)]
      · have hdy : d (DirectSum.decompose 𝒜 y_raw (n - 1)).1 ∈ 𝒜 n := by
          simpa [sub_add_cancel] using h.map_mem (DirectSum.decompose 𝒜 y_raw (n - 1)).2
        change (DirectSum.decompose 𝒜 (d (DirectSum.decompose 𝒜 y_raw (n - 1)).1) n : A) = d y
        rw [DirectSum.decompose_of_mem_same 𝒜 hdy]
        rfl
      · intro k _ hk
        have hdk : d (DirectSum.decompose 𝒜 y_raw k).1 ∈ 𝒜 (k + 1) :=
          h.map_mem (DirectSum.decompose 𝒜 y_raw k).2
        have hne : k + 1 ≠ n := by omega
        change (DirectSum.decompose 𝒜 (d (DirectSum.decompose 𝒜 y_raw k).1) n : A) = 0
        rw [DirectSum.decompose_of_mem_ne 𝒜 hdk hne]
      · intro hnot
        exact False.elim (hnot hmem)
    · rw [DFinsupp.notMem_support_iff] at hmem
      have hy0 : y = 0 := by simp [y, GradedRing.proj_apply, hmem]
      rw [hy0, map_zero]
      have hsum0 : (∑ k ∈ (DirectSum.decompose 𝒜 y_raw).support,
          (DirectSum.decompose 𝒜 (d (DirectSum.decompose 𝒜 y_raw k).1) n : A)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = n - 1
        · have hk0 : (DirectSum.decompose 𝒜 y_raw (n - 1) : A) = 0 := hy0
          subst hk
          rw [hk0, LinearMap.map_zero]
          change ((DirectSum.decomposeAddEquiv 𝒜 0) n : A) = 0
          rw [map_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
        · have hdk : d (DirectSum.decompose 𝒜 y_raw k).1 ∈ 𝒜 (k + 1) :=
            h.map_mem (DirectSum.decompose 𝒜 y_raw k).2
          exact DirectSum.decompose_of_mem_ne 𝒜 hdk (by omega : k + 1 ≠ n)
      exact hsum0
  rw [← hcomm, hy_raw, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx]

private lemma iwasawa_H1_linear_dep {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℝ}
    (hα : α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ α₃ ≠ 0 ∨ α₄ ≠ 0)
    (eq1 : (α₁ * β₃ - α₃ * β₁) + (α₂ * β₄ - α₄ * β₂) = 0)
    (eq2 : (α₁ * β₄ - α₄ * β₁) - (α₂ * β₃ - α₃ * β₂) = 0)
    (eq3 : α₁ * β₂ - α₂ * β₁ = 0)
    (eq4 : α₃ * β₄ - α₄ * β₃ = 0) :
    ∃ c : ℝ, β₁ = c * α₁ ∧ β₂ = c * α₂ ∧ β₃ = c * α₃ ∧ β₄ = c * α₄ := by
  by_cases hα₁ : α₁ = 0
  · by_cases hα₂ : α₂ = 0
    · have h34_ne : α₃ ^ 2 + α₄ ^ 2 ≠ 0 := by
        intro h0
        have hα₃ : α₃ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg α₄]) (sq_nonneg α₃))
        have hα₄ : α₄ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg α₃]) (sq_nonneg α₄))
        rcases hα with h | h | h | h <;> contradiction
      have hβ₁ : β₁ = 0 := by
        have hlin : (α₃ ^ 2 + α₄ ^ 2) * β₁ = 0 := by
          linear_combination -α₃ * eq1 - α₄ * eq2 + (α₃ * β₃ + α₄ * β₄) * hα₁ +
            (α₃ * β₄ - α₄ * β₃) * hα₂
        exact (mul_eq_zero.mp hlin).resolve_left h34_ne
      have hβ₂ : β₂ = 0 := by
        have hlin : (α₃ ^ 2 + α₄ ^ 2) * β₂ = 0 := by
          linear_combination -α₄ * eq1 + α₃ * eq2 - (α₃ * β₄ - α₄ * β₃) * hα₁ +
            (α₃ * β₃ + α₄ * β₄) * hα₂
        exact (mul_eq_zero.mp hlin).resolve_left h34_ne
      by_cases hα₃ : α₃ = 0
      · have hα₄ : α₄ ≠ 0 := by rcases hα with h | h | h | h <;> simp_all
        refine ⟨β₄ / α₄, by simp [hα₁, hβ₁], by simp [hα₂, hβ₂], ?_, (div_mul_cancel₀ β₄ hα₄).symm⟩
        have hβ₃ : β₃ = 0 := by
          have hmul : α₄ * β₃ = 0 := by linear_combination -eq4 + β₄ * hα₃
          exact (mul_eq_zero.mp hmul).resolve_left hα₄
        simp [hα₃, hβ₃]
      · refine ⟨β₃ / α₃, by simp [hα₁, hβ₁], by simp [hα₂, hβ₂], (div_mul_cancel₀ β₃ hα₃).symm, ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff hα₃]
        linear_combination eq4
    · have hβ₁ : β₁ = 0 := by
        have hmul : α₂ * β₁ = 0 := by linear_combination -eq3 + β₂ * hα₁
        exact (mul_eq_zero.mp hmul).resolve_left hα₂
      refine ⟨β₂ / α₂, by simp [hα₁, hβ₁], (div_mul_cancel₀ β₂ hα₂).symm, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hα₂]
        linear_combination -eq2 + β₄ * hα₁ - α₄ * hβ₁
      · rw [div_mul_eq_mul_div, eq_div_iff hα₂]
        linear_combination eq1 - β₃ * hα₁ + α₃ * hβ₁
  · refine ⟨β₁ / α₁, (div_mul_cancel₀ β₁ hα₁).symm, ?_, ?_, ?_⟩
    · have hmul : α₁ * (β₂ - (β₁ / α₁) * α₂) = 0 := by
        linear_combination eq3 + α₂ * (div_mul_cancel₀ β₁ hα₁).symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁)
    · have hpos : α₁ ^ 2 + α₂ ^ 2 ≠ 0 := fun h0 ↦ hα₁
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg α₂]) (sq_nonneg α₁)))
      have hβ₁ : β₁ = (β₁ / α₁) * α₁ := (div_mul_cancel₀ β₁ hα₁).symm
      have hβ₂ : β₂ = (β₁ / α₁) * α₂ := by
        have hmul : α₁ * (β₂ - (β₁ / α₁) * α₂) = 0 := by linear_combination eq3 + α₂ * hβ₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁)
      have hβ₄ : β₄ = (β₁ / α₁) * α₄ := by
        have hmul : (α₁ ^ 2 + α₂ ^ 2) * (β₄ - (β₁ / α₁) * α₄) = 0 := by
          linear_combination α₂ * eq1 + α₁ * eq2 - 2 * α₃ * eq3 +
            (α₁ * α₄ - α₂ * α₃) * hβ₁ + (α₁ * α₃ + α₂ * α₄) * hβ₂
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)
      have hmul : α₁ * (β₃ - (β₁ / α₁) * α₃) = 0 := by
        linear_combination eq1 + α₃ * hβ₁ + α₄ * hβ₂ - α₂ * hβ₄
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁)
    · have hpos : α₁ ^ 2 + α₂ ^ 2 ≠ 0 := fun h0 ↦ hα₁
        (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg α₂]) (sq_nonneg α₁)))
      have hβ₁ : β₁ = (β₁ / α₁) * α₁ := (div_mul_cancel₀ β₁ hα₁).symm
      have hβ₂ : β₂ = (β₁ / α₁) * α₂ := by
        have hmul : α₁ * (β₂ - (β₁ / α₁) * α₂) = 0 := by linear_combination eq3 + α₂ * hβ₁
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα₁)
      have hmul : (α₁ ^ 2 + α₂ ^ 2) * (β₄ - (β₁ / α₁) * α₄) = 0 := by
        linear_combination α₂ * eq1 + α₁ * eq2 - 2 * α₃ * eq3 +
          (α₁ * α₄ - α₂ * α₃) * hβ₁ + (α₁ * α₃ + α₂ * α₄) * hβ₂
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hpos)

private lemma iwasawa_diff_eq_cup_coords {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ : ℝ} {γ : Fin 6 → ℝ}
    (hab_eq : iwasawaDiff (∑ i : Fin 6, γ i • iwasawaGen i) =
      (α₁ • iwasawaGen 0 + α₂ • iwasawaGen 1 + α₃ • iwasawaGen 2 + α₄ • iwasawaGen 3) *
      (β₁ • iwasawaGen 0 + β₂ • iwasawaGen 1 + β₃ • iwasawaGen 2 + β₄ • iwasawaGen 3)) :
    (α₁ * β₃ - α₃ * β₁) + (α₂ * β₄ - α₄ * β₂) = 0 ∧
    (α₁ * β₄ - α₄ * β₁) - (α₂ * β₃ - α₃ * β₂) = 0 ∧
    α₁ * β₂ - α₂ * β₁ = 0 ∧
    α₃ * β₄ - α₄ * β₃ = 0 := by
  rw [four_gen_mul_four_gen, iwasawaDiff_sum_gen] at hab_eq
  have hcoord : ∀ s : Finset (Fin 6),
      (α₁ * β₂ - α₂ * β₁) * (if ({0, 1} : Finset (Fin 6)) = s then 1 else 0) +
      (α₁ * β₃ - α₃ * β₁) * (if ({0, 2} : Finset (Fin 6)) = s then 1 else 0) +
      (α₁ * β₄ - α₄ * β₁) * (if ({0, 3} : Finset (Fin 6)) = s then 1 else 0) +
      (α₂ * β₃ - α₃ * β₂) * (if ({1, 2} : Finset (Fin 6)) = s then 1 else 0) +
      (α₂ * β₄ - α₄ * β₂) * (if ({1, 3} : Finset (Fin 6)) = s then 1 else 0) +
      (α₃ * β₄ - α₄ * β₃) * (if ({2, 3} : Finset (Fin 6)) = s then 1 else 0) =
      γ 4 * ((if ({0, 2} : Finset (Fin 6)) = s then 1 else 0) -
        (if ({1, 3} : Finset (Fin 6)) = s then 1 else 0)) +
      γ 5 * ((if ({1, 2} : Finset (Fin 6)) = s then 1 else 0) +
        (if ({0, 3} : Finset (Fin 6)) = s then 1 else 0)) := by
    intro s
    have h := congrArg (fun x ↦ (stdExteriorBasis ℝ 6).repr x s) hab_eq.symm
    simpa only [map_add, map_sub, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul] using h
  have eq3 : α₁ * β₂ - α₂ * β₁ = 0 := by
    have h := hcoord {0, 1}
    simp only [show ¬(({0, 2} : Finset (Fin 6)) = {0, 1}) by decide,
      show ¬(({0, 3} : Finset (Fin 6)) = {0, 1}) by decide,
      show ¬(({1, 2} : Finset (Fin 6)) = {0, 1}) by decide,
      show ¬(({1, 3} : Finset (Fin 6)) = {0, 1}) by decide,
      show ¬(({2, 3} : Finset (Fin 6)) = {0, 1}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, sub_zero] at h
    exact h
  have eq4 : α₃ * β₄ - α₄ * β₃ = 0 := by
    have h := hcoord {2, 3}
    simp only [show ¬(({0, 1} : Finset (Fin 6)) = {2, 3}) by decide,
      show ¬(({0, 2} : Finset (Fin 6)) = {2, 3}) by decide,
      show ¬(({0, 3} : Finset (Fin 6)) = {2, 3}) by decide,
      show ¬(({1, 2} : Finset (Fin 6)) = {2, 3}) by decide,
      show ¬(({1, 3} : Finset (Fin 6)) = {2, 3}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
    exact h
  have eq02 : α₁ * β₃ - α₃ * β₁ = γ 4 := by
    have h := hcoord {0, 2}
    simp only [show ¬(({0, 1} : Finset (Fin 6)) = {0, 2}) by decide,
      show ¬(({0, 3} : Finset (Fin 6)) = {0, 2}) by decide,
      show ¬(({1, 2} : Finset (Fin 6)) = {0, 2}) by decide,
      show ¬(({1, 3} : Finset (Fin 6)) = {0, 2}) by decide,
      show ¬(({2, 3} : Finset (Fin 6)) = {0, 2}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
    exact h
  have eq13 : α₂ * β₄ - α₄ * β₂ = -γ 4 := by
    have h := hcoord {1, 3}
    simp only [show ¬(({0, 1} : Finset (Fin 6)) = {1, 3}) by decide,
      show ¬(({0, 2} : Finset (Fin 6)) = {1, 3}) by decide,
      show ¬(({0, 3} : Finset (Fin 6)) = {1, 3}) by decide,
      show ¬(({1, 2} : Finset (Fin 6)) = {1, 3}) by decide,
      show ¬(({2, 3} : Finset (Fin 6)) = {1, 3}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h
    linear_combination h
  have eq03 : α₁ * β₄ - α₄ * β₁ = γ 5 := by
    have h := hcoord {0, 3}
    simp only [show ¬(({0, 1} : Finset (Fin 6)) = {0, 3}) by decide,
      show ¬(({0, 2} : Finset (Fin 6)) = {0, 3}) by decide,
      show ¬(({1, 2} : Finset (Fin 6)) = {0, 3}) by decide,
      show ¬(({1, 3} : Finset (Fin 6)) = {0, 3}) by decide,
      show ¬(({2, 3} : Finset (Fin 6)) = {0, 3}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
    exact h
  have eq12 : α₂ * β₃ - α₃ * β₂ = γ 5 := by
    have h := hcoord {1, 2}
    simp only [show ¬(({0, 1} : Finset (Fin 6)) = {1, 2}) by decide,
      show ¬(({0, 2} : Finset (Fin 6)) = {1, 2}) by decide,
      show ¬(({0, 3} : Finset (Fin 6)) = {1, 2}) by decide,
      show ¬(({1, 3} : Finset (Fin 6)) = {1, 2}) by decide,
      show ¬(({2, 3} : Finset (Fin 6)) = {1, 2}) by decide, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, sub_zero] at h
    exact h
  refine ⟨by linear_combination eq02 + eq13, by linear_combination eq03 - eq12, eq3, eq4⟩

/-- **Lemma 2.1 (`\label{products}`, `arXiv:2304.10296`)**:
Let $A$ be the real minimal model of the Iwasawa manifold. If $z_1 z_2 = 0$ for non-zero
cohomology classes $z_1, z_2 \in H^1(A)$, then $z_2 = c z_1$ for some real number $c$. -/
theorem iwasawa_H1_cup_eq_zero_imp_smul
    {z₁ z₂ : iwasawaCDGA.1.Cohomology}
    (hz₁_deg : z₁ ∈ iwasawaCDGA.1.cohomologyGrading 1)
    (hz₂_deg : z₂ ∈ iwasawaCDGA.1.cohomologyGrading 1)
    (hz₁_ne : z₁ ≠ 0) (_hz₂_ne : z₂ ≠ 0) (hprod : z₁ * z₂ = 0) :
    ∃ c : ℝ, z₂ = c • z₁ := by
  obtain ⟨α₁, α₂, α₃, α₄, ha_mem, ha_d, hcla⟩ := iwasawa_H1_rep_exists z₁ hz₁_deg
  obtain ⟨β₁, β₂, β₃, β₄, hb_mem, hb_d, hclb⟩ := iwasawa_H1_rep_exists z₂ hz₂_deg
  let a := α₁ • iwasawaGen 0 + α₂ • iwasawaGen 1 + α₃ • iwasawaGen 2 + α₄ • iwasawaGen 3
  let b := β₁ • iwasawaGen 0 + β₂ • iwasawaGen 1 + β₃ • iwasawaGen 2 + β₄ • iwasawaGen 3
  have hab_bdry : a * b ∈ LinearMap.range iwasawaDiff := by
    have h0 : Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
        (⟨a, iwasawaCDGA.1.mem_cycles.mpr ha_d⟩ *
          ⟨b, iwasawaCDGA.1.mem_cycles.mpr hb_d⟩) = 0 := by
      rw [map_mul, hcla, hclb, hprod]
    rwa [iwasawaCDGA.1.quotientMk_eq_zero_iff,
      iwasawaCDGA.1.mem_boundaries] at h0
  have hab_mem2 : a * b ∈ degOneGrading ℝ 6 2 := by
    have hm := SetLike.mul_mem_graded ha_mem hb_mem
    simpa only [show (1 : ℤ) + 1 = 2 by decide] using hm
  obtain ⟨w, hw_mem, hab_eq⟩ := exists_homog_preimage_of_mem_range
    iwasawaCDGA.1 2 hab_mem2 hab_bdry
  obtain ⟨γ, rfl⟩ := (mem_degOneGrading_one_iff_sum ℝ 6 w).mp hw_mem
  obtain ⟨eq1, eq2, eq3, eq4⟩ := iwasawa_diff_eq_cup_coords hab_eq
  have hα_ne : α₁ ≠ 0 ∨ α₂ ≠ 0 ∨ α₃ ≠ 0 ∨ α₄ ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h1, h2, h3, h4⟩
    apply hz₁_ne
    rw [← hcla]
    have ha0 : a = 0 := by simp [a, h1, h2, h3, h4]
    have : (⟨a, iwasawaCDGA.1.mem_cycles.mpr ha_d⟩ : iwasawaCDGA.1.cycles) = 0 := Subtype.ext ha0
    rw [this, map_zero]
  obtain ⟨c, hβ₁, hβ₂, hβ₃, hβ₄⟩ := iwasawa_H1_linear_dep hα_ne eq1 eq2 eq3 eq4
  refine ⟨c, ?_⟩
  have hba : b = c • a := by
    dsimp only [a, b]
    rw [hβ₁, hβ₂, hβ₃, hβ₄]
    simp only [smul_add, smul_smul]
  rw [← hclb, ← hcla]
  exact congrArg (Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal) (Subtype.ext hba)

/-- **Corollary 2.2 (`\label{iwasawamassey}`, `arXiv:2304.10296`)**:
Every real $n$-fold Massey product $\langle z_0, \dots, z_{n-1} \rangle$ ($n \ge 3$) on the real
minimal model $A$ of the Iwasawa manifold with $z_i \in H^1(A)$ is trivial whenever defined. -/
theorem iwasawa_masseyTrivial_of_deg_one
    {n : ℕ} (hn : 3 ≤ n) (z : Fin n → iwasawaCDGA.1.Cohomology)
    (hz_deg : ∀ i : Fin n, z i ∈ iwasawaCDGA.1.cohomologyGrading 1)
    (hdef : iwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ n) (fun _ ↦ 1) z) :
    iwasawaCDGA.1.IsMasseyTrivial (by omega : 2 ≤ n) (fun _ ↦ 1) z := by
  by_cases hzero : ∃ i : Fin n, z i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact iwasawaCDGA.1.isMasseyTrivial_of_zero_entry i₀ hi₀ hdef
  · push Not at hzero
    obtain ⟨a, hS⟩ :=
      (TauCeti.IsDGAlgebra.isMasseyDefined_iff iwasawaCDGA.1 (by omega : 2 ≤ n)
        (fun _ ↦ 1) z).mp hdef
    have hadj : ∀ k : ℕ, (hk : k + 1 < n) →
        z ⟨k, by omega⟩ * z ⟨k + 1, hk⟩ = 0 := by
      intro k hk
      let ik : Fin n := ⟨k, by omega⟩
      let ik1 : Fin n := ⟨k + 1, hk⟩
      have hlt : ik < ik1 := Nat.lt_succ_self k
      have hnot : ¬(ik.val = 0 ∧ ik1.val + 1 = n) := by
        intro ⟨h0, h1⟩
        dsimp [ik, ik1] at h0 h1
        omega
      have hd := hS.d_val hlt hnot
      have hIco : Finset.Ico ik ik1 = {ik} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_iff_val_le_val,
          Fin.lt_def, Fin.ext_iff, ik, ik1]
        omega
      rw [hIco, Finset.sum_singleton] at hd
      have hmin : (⟨min (ik.val + 1) (n - 1), by omega⟩ : Fin n) = ik1 := by
        ext; dsimp [ik, ik1]; omega
      rw [hmin] at hd
      have hdeg_kk : TauCeti.IsDGAlgebra.masseyDegree (fun _ : Fin n ↦ (1 : ℤ)) ik ik = 1 := by
        simp
      rw [hdeg_kk, show (1 : ℤ).negOnePow = -1 by decide] at hd
      have hprod_eq : a ik ik * a ik1 ik1 = iwasawaDiff (-a ik ik1) := by
        rw [map_neg, hd]
        change a ik ik * a ik1 ik1 = -((-1 : ℤ) • (a ik ik * a ik1 ik1))
        rw [neg_one_zsmul, neg_neg]
      rw [← hS.diag_class ik, ← hS.diag_class ik1, ← map_mul,
        iwasawaCDGA.1.quotientMk_eq_zero_iff, iwasawaCDGA.1.mem_boundaries]
      exact ⟨-a ik ik1, hprod_eq.symm⟩
    have hsmul : ∀ k : ℕ, (hk : k < n) → ∃ c : ℝ, z ⟨k, hk⟩ = c • z ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact ⟨1, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨c₁, hc₁⟩ := ih (by omega)
        obtain ⟨c₂, hc₂⟩ := iwasawa_H1_cup_eq_zero_imp_smul
          (hz_deg ⟨k, by omega⟩) (hz_deg ⟨k + 1, hk⟩)
          (hzero ⟨k, by omega⟩) (hzero ⟨k + 1, hk⟩) (hadj k hk)
        exact ⟨c₂ * c₁, by rw [hc₂, hc₁, smul_smul]⟩
    choose c hc using fun i : Fin n ↦ hsmul i.val i.isLt
    have h0mem := hS.mem_grading (i := ⟨0, by omega⟩) (j := ⟨0, by omega⟩) le_rfl (by omega)
    rw [TauCeti.IsDGAlgebra.masseyDegree_self] at h0mem
    have h0cyc := iwasawaCDGA.1.mem_cycles.mp (hS.diag_mem_cycles ⟨0, by omega⟩)
    have h0cl := hS.diag_class ⟨0, by omega⟩
    let a₀ := a ⟨0, by omega⟩ ⟨0, by omega⟩
    have ha₀_sq : a₀ * a₀ = 0 := by
      have hkc := iwasawaCDGA.2.mul_comm_koszul h0mem h0mem
      rw [show (1 * 1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul] at hkc
      have h2 : a₀ * a₀ + a₀ * a₀ = 0 := by
        conv_lhs => rhs; rw [hkc]
        exact add_neg_cancel _
      have h3 : (2 : ℝ) • (a₀ * a₀) = 0 := by rw [two_smul]; exact h2
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    let a' : Fin n → Fin n → ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
      fun i j ↦ if i = j then c i • a₀ else 0
    refine (iwasawaCDGA.1.isMasseyTrivial_iff (by omega : 2 ≤ n)
      (fun _ : Fin n ↦ (1 : ℤ)) z).mpr ⟨a', ?_, 0, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j hij _
        dsimp [a']
        split_ifs with heq
        · subst heq
          rw [TauCeti.IsDGAlgebra.masseyDegree_self]
          exact Submodule.smul_mem _ _ h0mem
        · exact zero_mem _
      · intro i
        dsimp [a']
        simp only [↓reduceIte]
        have hdi : iwasawaDiff (c i • a₀) = 0 := by rw [map_smul, h0cyc, smul_zero]
        refine ⟨iwasawaCDGA.1.mem_cycles.mpr hdi, ?_⟩
        change Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
          (c i • (⟨a₀, iwasawaCDGA.1.mem_cycles.mpr h0cyc⟩ : iwasawaCDGA.1.cycles)) = _
        change c i • Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal _ = _
        rw [h0cl, hc i]
      · intro i j hij _
        dsimp [a']
        simp only [ne_of_lt hij, ↓reduceIte, map_zero]
        symm
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        by_cases hik : i = k
        · subst hik
          by_cases hnext : (⟨min (i.val + 1) (n - 1), by omega⟩ : Fin n) = j
          · simp only [↓reduceIte, hnext, smul_mul_smul_comm, ha₀_sq, smul_zero]
          · simp only [↓reduceIte, hnext, mul_zero, smul_zero]
        · simp only [hik, ↓reduceIte, zero_mul, smul_zero]
    · rw [map_zero, TauCeti.IsDGAlgebra.masseyCocycle_def, eq_comm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      dsimp [a']
      by_cases h0k : (⟨0, by omega⟩ : Fin n) = k
      · have hk0 : k.val = 0 := (congrArg Fin.val h0k).symm
        have hmin_eq : (⟨min (k.val + 1) (n - 1), by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
          ext; dsimp; omega
        have h1ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
          intro h1; have := congrArg Fin.val h1; dsimp at this; omega
        simp only [h0k, ↓reduceIte, hmin_eq, h1ne, mul_zero, smul_zero]
      · simp only [h0k, ↓reduceIte, zero_mul, smul_zero]

/-! ### Complexification of the Iwasawa model and non-trivial triple Massey product -/

/-- The complexification `A ⊗[ℝ] ℂ` of the real minimal model of the Iwasawa manifold. -/
noncomputable abbrev iwasawaComplexDG := iwasawaCDGA.1.baseChange ℂ

/-- Holomorphic `(1,0)`-forms `φ₁, φ₂, φ₃` (`φ_j = η_{2j-1} + i η_{2j}`) in `A ⊗[ℝ] ℂ`. -/
noncomputable def iwasawaHolForm (j : Fin 3) : ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen ⟨2 * j.val, by omega⟩ +
    Complex.I ⊗ₜ[ℝ] iwasawaGen ⟨2 * j.val + 1, by omega⟩

/-- Antiholomorphic `(0,1)`-forms `\bar{φ}_j = η_{2j-1} - i η_{2j}` in `A ⊗[ℝ] ℂ`. -/
noncomputable def iwasawaAntiHolForm (j : Fin 3) : ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen ⟨2 * j.val, by omega⟩ -
    Complex.I ⊗ₜ[ℝ] iwasawaGen ⟨2 * j.val + 1, by omega⟩

/-- Each holomorphic `(1,0)`-form `ω_j` lies in degree `1` of `ℂ ⊗[ℝ] A`. -/
lemma iwasawaHolForm_mem_one (j : Fin 3) :
    iwasawaHolForm j ∈ (degOneGrading ℝ 6 1).baseChange ℂ :=
  add_mem (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))
    (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))

private lemma iwasawaHolForm_zero :
    iwasawaHolForm 0 = (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 0 + Complex.I ⊗ₜ[ℝ] iwasawaGen 1 := by
  dsimp only [iwasawaHolForm]; congr 2

private lemma iwasawaHolForm_one :
    iwasawaHolForm 1 = (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 2 + Complex.I ⊗ₜ[ℝ] iwasawaGen 3 := by
  dsimp only [iwasawaHolForm]; congr 2

private lemma iwasawaHolForm_two :
    iwasawaHolForm 2 = (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 4 + Complex.I ⊗ₜ[ℝ] iwasawaGen 5 := by
  dsimp only [iwasawaHolForm]; congr 2

lemma iwasawaHolForm_d_zero : iwasawaDiff.baseChange ℂ (iwasawaHolForm 0) = 0 := by
  simp [iwasawaHolForm, LinearMap.baseChange_tmul, iwasawaDGen]

lemma iwasawaHolForm_d_one : iwasawaDiff.baseChange ℂ (iwasawaHolForm 1) = 0 := by
  simp [iwasawaHolForm, LinearMap.baseChange_tmul, iwasawaDGen]

private lemma iwasawaHolForm_d_two :
    iwasawaDiff.baseChange ℂ (iwasawaHolForm 2) = iwasawaHolForm 0 * iwasawaHolForm 1 := by
  rw [iwasawaHolForm_zero, iwasawaHolForm_one, iwasawaHolForm_two]
  simp only [map_add, LinearMap.baseChange_tmul, iwasawaDiff_gen, iwasawaDGen,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    Complex.I_mul_I, TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.neg_tmul]
  abel

private lemma iwasawaHolForm_sq_zero (j : Fin 3) :
    iwasawaHolForm j * iwasawaHolForm j = 0 := by
  have hsq1 : iwasawaGen ⟨2 * j.val, by omega⟩ * iwasawaGen ⟨2 * j.val, by omega⟩ = 0 :=
    extGen_mul_self ℝ 6 _
  have hsq2 : iwasawaGen ⟨2 * j.val + 1, by omega⟩ * iwasawaGen ⟨2 * j.val + 1, by omega⟩ = 0 :=
    extGen_mul_self ℝ 6 _
  have hswap : iwasawaGen ⟨2 * j.val + 1, by omega⟩ * iwasawaGen ⟨2 * j.val, by omega⟩ =
      -(iwasawaGen ⟨2 * j.val, by omega⟩ * iwasawaGen ⟨2 * j.val + 1, by omega⟩) :=
    extGen_mul_swap ℝ 6 _ _
  simp only [iwasawaHolForm, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    hsq1, hsq2, hswap, TensorProduct.tmul_zero, TensorProduct.tmul_neg, zero_add, add_zero,
    mul_one, one_mul]
  exact neg_add_cancel _

private noncomputable def complexCoord (s : Finset (Fin 6)) :
    ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₗ[ℂ] ℂ :=
  (Algebra.TensorProduct.rid ℝ ℂ ℂ).toLinearMap.comp
    (LinearMap.baseChange ℂ ((stdExteriorBasis ℝ 6).coord s))

@[simp]
private lemma complexCoord_tmul (c : ℂ) (x : ExteriorAlgebra ℝ (Fin 6 → ℝ)) (s : Finset (Fin 6)) :
    complexCoord s (c ⊗ₜ[ℝ] x) = c * (((stdExteriorBasis ℝ 6).coord s x : ℝ) : ℂ) := by
  simp [complexCoord, mul_comm]

private abbrev iwasawaLowFinset (s : Finset (Fin 6)) : Prop := 2 ≤ #(s ∩ {0, 1, 2, 3})

private lemma iwasawaLowFinset_upward ⦃s t : Finset (Fin 6)⦄ (hst : s ⊆ t)
    (hs : iwasawaLowFinset s) : iwasawaLowFinset t :=
  le_trans hs (Finset.card_le_card (Finset.inter_subset_inter_right hst))

private lemma iwasawaDiff_mem_low (x : ExteriorAlgebra ℝ (Fin 6 → ℝ)) :
    iwasawaDiff x ∈ upwardClosedBasisSpan ℝ 6 iwasawaLowFinset := by
  have hgen : ∀ i : Fin 6, iwasawaDiff (iwasawaGen i) ∈
      upwardClosedBasisSpan ℝ 6 iwasawaLowFinset := by
    intro i; rw [iwasawaDiff_gen]
    fin_cases i <;> dsimp only [iwasawaDGen, iwasawaGen] <;>
      try simp only [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3)]
    all_goals first | exact zero_mem _ |
      exact sub_mem
        (Submodule.subset_span (Set.mem_image_of_mem _ (by decide : iwasawaLowFinset {0, 2})))
        (Submodule.subset_span (Set.mem_image_of_mem _ (by decide : iwasawaLowFinset {1, 3}))) |
      exact add_mem
        (Submodule.subset_span (Set.mem_image_of_mem _ (by decide : iwasawaLowFinset {1, 2})))
        (Submodule.subset_span (Set.mem_image_of_mem _ (by decide : iwasawaLowFinset {0, 3})))
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    have h0 : iwasawaDiff (algebraMap ℝ _ c) = 0 := by
      dsimp [iwasawaDiff]; exact degOneExteriorDiff_algebraMap ℝ 6 iwasawaDGen iwasawaDGen_mem c
    rw [h0]; exact zero_mem _
  | add u v ihu ihv =>
    rw [map_add]; exact add_mem ihu ihv
  | ι_mul y v ihy =>
    have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • iwasawaGen i := by
      simp only [iwasawaGen_def, extGen_def, ← map_smul, ← map_sum]
      congr 1; ext j; simp [Pi.single_apply]
    have hv1 : ExteriorAlgebra.ι ℝ v ∈ degOneGrading ℝ 6 1 := ι_mem_degOneGrading_one ℝ 6 v
    change iwasawaDiff (ExteriorAlgebra.ι ℝ v * y) ∈ upwardClosedBasisSpan ℝ 6 iwasawaLowFinset
    rw [iwasawaDiff, degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem hv1 y]
    refine add_mem ?_ ?_
    · refine mul_mem_upwardClosedBasisSpan_right ℝ 6 iwasawaLowFinset_upward ?_ y
      change iwasawaDiff (ExteriorAlgebra.ι ℝ v) ∈ upwardClosedBasisSpan ℝ 6 iwasawaLowFinset
      rw [hv, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ (v i) (hgen i)
    · refine Submodule.smul_mem _ _ ?_
      exact mul_mem_upwardClosedBasisSpan_left ℝ 6 iwasawaLowFinset_upward
        (ExteriorAlgebra.ι ℝ v) ihy

lemma coord_eq_zero_of_mem_degOneGrading_of_ne {p : ℤ}
    {y : ExteriorAlgebra ℝ (Fin 6 → ℝ)} (hy : y ∈ degOneGrading ℝ 6 p)
    {t : Finset (Fin 6)} (hpt : p ≠ (t.card : ℤ)) :
    (stdExteriorBasis ℝ 6).coord t y = 0 := by
  have hcomp : ((DirectSum.component ℝ ℤ (fun q ↦ ↥(degOneGrading ℝ 6 q)) (t.card : ℤ))
      (DirectSum.decomposeAlgEquiv (degOneGrading ℝ 6) y) :
      ExteriorAlgebra ℝ (Fin 6 → ℝ)) = 0 := by
    change (DirectSum.decompose (degOneGrading ℝ 6) y (t.card : ℤ) :
      ExteriorAlgebra ℝ (Fin 6 → ℝ)) = 0
    rw [DirectSum.decompose_of_mem_ne (degOneGrading ℝ 6) hy hpt]
  conv_lhs at hcomp => rw [← (stdExteriorBasis ℝ 6).sum_repr y]
  rw [map_sum, map_sum, Submodule.coe_sum] at hcomp
  have hterm : ∀ u : Finset (Fin 6),
      ((DirectSum.component ℝ ℤ (fun q ↦ ↥(degOneGrading ℝ 6 q)) (t.card : ℤ))
        (DirectSum.decomposeAlgEquiv (degOneGrading ℝ 6)
          ((stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u)) :
        ExteriorAlgebra ℝ (Fin 6 → ℝ)) =
      if u.card = t.card then
        (stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u
      else 0 := by
    intro u
    have hu : (stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u ∈
        degOneGrading ℝ 6 (u.card : ℤ) :=
      Submodule.smul_mem _ _ (stdExteriorBasis_mem_grading ℝ 6 u)
    change (DirectSum.decompose (degOneGrading ℝ 6)
      ((stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u) (t.card : ℤ) :
      ExteriorAlgebra ℝ (Fin 6 → ℝ)) = _
    by_cases hcard : u.card = t.card
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcard h), ← hcard,
        DirectSum.decompose_of_mem_same (degOneGrading ℝ 6) hu]
    · have hcard_z : (u.card : ℤ) ≠ (t.card : ℤ) := by exact_mod_cast hcard
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcard),
        DirectSum.decompose_of_mem_ne (degOneGrading ℝ 6) hu hcard_z]
  have hsum : (∑ u : Finset (Fin 6),
      ((DirectSum.component ℝ ℤ (fun q ↦ ↥(degOneGrading ℝ 6 q)) (t.card : ℤ))
        (DirectSum.decomposeAlgEquiv (degOneGrading ℝ 6)
          ((stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u)) :
        ExteriorAlgebra ℝ (Fin 6 → ℝ))) = 0 := hcomp
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u] at hsum
  have hlin := Fintype.linearIndependent_iff.mp (stdExteriorBasis ℝ 6).linearIndependent
    (fun u ↦ if u.card = t.card then (stdExteriorBasis ℝ 6).coord u y else 0)
  have hcomp' : ∑ u : Finset (Fin 6),
      (if u.card = t.card then (stdExteriorBasis ℝ 6).coord u y else 0) •
        stdExteriorBasis ℝ 6 u = 0 := by
    have hrew : (∑ u : Finset (Fin 6),
        if u.card = t.card then (stdExteriorBasis ℝ 6).coord u y • stdExteriorBasis ℝ 6 u
        else 0) =
      ∑ u : Finset (Fin 6),
        (if u.card = t.card then (stdExteriorBasis ℝ 6).coord u y else 0) •
          stdExteriorBasis ℝ 6 u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hcard : u.card = t.card
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcard h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcard h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcard),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hcard), zero_smul]
    rwa [← hrew]
  simpa using hlin hcomp' t

/-- **Section 2 (`arXiv:2304.10296`)**:
Over $\mathbb{C}$, the complexified Iwasawa model $A \otimes_{\mathbb{R}} \mathbb{C}$ carries the
non-trivial triple Massey product $\langle [\phi_1], [\phi_1], [\phi_2] \rangle$. -/
theorem iwasawaComplex_tripleMassey_not_trivial :
    let φ₁ : iwasawaComplexDG.Cohomology :=
      Ideal.Quotient.mk iwasawaComplexDG.boundaries.asIdeal
        ⟨iwasawaHolForm 0, iwasawaComplexDG.mem_cycles.mpr iwasawaHolForm_d_zero⟩
    let φ₂ : iwasawaComplexDG.Cohomology :=
      Ideal.Quotient.mk iwasawaComplexDG.boundaries.asIdeal
        ⟨iwasawaHolForm 1, iwasawaComplexDG.mem_cycles.mpr iwasawaHolForm_d_one⟩
    iwasawaComplexDG.IsMasseyDefined (by omega : 2 ≤ 3) ![1, 1, 1] ![φ₁, φ₁, φ₂] ∧
      ¬ iwasawaComplexDG.IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 1, 1] ![φ₁, φ₁, φ₂] := by
  dsimp only
  constructor
  · rw [TauCeti.IsDGAlgebra.isMasseyDefined_iff]
    refine ⟨fun i j ↦ match i.val, j.val with
      | 0, 0 => iwasawaHolForm 0
      | 1, 1 => iwasawaHolForm 0
      | 2, 2 => iwasawaHolForm 1
      | 0, 1 => 0
      | 1, 2 => -iwasawaHolForm 2
      | _, _ => 0, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hnot
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact absurd hnot (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            TauCeti.IsDGAlgebra.masseyDegree_self,
            TauCeti.IsDGAlgebra.masseyDegree_three_zero_one,
            TauCeti.IsDGAlgebra.masseyDegree_three_one_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
           first
           | exact iwasawaHolForm_mem_one 0
           | exact zero_mem _
           | exact neg_mem (iwasawaHolForm_mem_one 2)
           | exact iwasawaHolForm_mem_one 1)
    · intro i
      fin_cases i
      · exact ⟨iwasawaComplexDG.mem_cycles.mpr iwasawaHolForm_d_zero, rfl⟩
      · exact ⟨iwasawaComplexDG.mem_cycles.mpr iwasawaHolForm_d_zero, rfl⟩
      · exact ⟨iwasawaComplexDG.mem_cycles.mpr iwasawaHolForm_d_one, rfl⟩
    · intro i j hij hnot
      have hIco01 : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
      have hIco12 : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact absurd hnot (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
            show min (0 + 1) (3 - 1) = 1 by decide, show min (1 + 1) (3 - 1) = 2 by decide,
            hIco01, hIco12, Finset.sum_singleton, TauCeti.IsDGAlgebra.masseyDegree_self,
            Matrix.cons_val_zero, Matrix.cons_val_one]
           first
           | (rw [map_zero, iwasawaHolForm_sq_zero 0, smul_zero])
           | (rw [map_neg, iwasawaHolForm_d_two, show (1 : ℤ).negOnePow = -1 by decide,
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]))
  · rw [iwasawaComplexDG.isTripleMasseyTrivial_iff_exists]
    rintro ⟨a₁, a₂, a₃, u, v, ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
      ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩, ⟨Ψ, hΨ⟩⟩
    have hdeg0_zero : ∀ y ∈ (degOneGrading ℝ 6 0).baseChange ℂ,
        iwasawaDiff.baseChange ℂ y = 0 := by
      intro y hy
      obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hy
      induction t using TensorProduct.inductionOn with
      | tmul c x =>
        rw [Submodule.coe_toBaseChange_tmul, LinearMap.baseChange_tmul,
          iwasawaDiff_eq_zero_on_zero x.2, TensorProduct.tmul_zero]
      | add x y ihx ihy =>
        rw [map_add, Submodule.coe_add, map_add,
          ihx (Submodule.toBaseChange ℂ _ x).2,
          ihy (Submodule.toBaseChange ℂ _ y).2, add_zero]
    have uniq1 : ∀ b ∈ (degOneGrading ℝ 6 1).baseChange ℂ, ∀ φ ∈ (degOneGrading ℝ 6 1).baseChange ℂ,
        ∀ (hb : iwasawaDiff.baseChange ℂ b = 0) (hφ : iwasawaDiff.baseChange ℂ φ = 0),
        Ideal.Quotient.mk iwasawaComplexDG.boundaries.asIdeal
          ⟨b, iwasawaComplexDG.mem_cycles.mpr hb⟩ =
        Ideal.Quotient.mk iwasawaComplexDG.boundaries.asIdeal
          ⟨φ, iwasawaComplexDG.mem_cycles.mpr hφ⟩ → b = φ := by
      intro b hb φ hφ hb0 hφ0 hcl
      have hsub : b - φ ∈ LinearMap.range (iwasawaDiff.baseChange ℂ) := by
        have hmem_bdry : (⟨b, iwasawaComplexDG.mem_cycles.mpr hb0⟩ : iwasawaComplexDG.cycles) -
            ⟨φ, iwasawaComplexDG.mem_cycles.mpr hφ0⟩ ∈ iwasawaComplexDG.boundaries.asIdeal :=
          Ideal.Quotient.eq.mp hcl
        exact iwasawaComplexDG.mem_boundaries.mp hmem_bdry
      obtain ⟨s, hs_mem, hs_eq⟩ := exists_homog_preimage_of_mem_range
        iwasawaComplexDG 1 (sub_mem hb hφ) hsub
      rw [show (1 : ℤ) - 1 = 0 by decide] at hs_mem
      rw [hdeg0_zero s hs_mem] at hs_eq
      exact sub_eq_zero.mp hs_eq.symm
    have ha₁_eq : a₁ = iwasawaHolForm 0 :=
      uniq1 a₁ ha₁_mem (iwasawaHolForm 0) (iwasawaHolForm_mem_one 0) da₁ iwasawaHolForm_d_zero cla₁
    have ha₂_eq : a₂ = iwasawaHolForm 0 :=
      uniq1 a₂ ha₂_mem (iwasawaHolForm 0) (iwasawaHolForm_mem_one 0) da₂ iwasawaHolForm_d_zero cla₂
    have ha₃_eq : a₃ = iwasawaHolForm 1 :=
      uniq1 a₃ ha₃_mem (iwasawaHolForm 1) (iwasawaHolForm_mem_one 1) da₃ iwasawaHolForm_d_one cla₃
    subst ha₁_eq ha₂_eq ha₃_eq
    have hdeg1_coords : ∀ x ∈ (degOneGrading ℝ 6 1).baseChange ℂ,
        x = ∑ i : Fin 6, complexCoord {i} x • ((1 : ℂ) ⊗ₜ[ℝ] iwasawaGen i) := by
      intro x hx
      obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ hx
      induction t using TensorProduct.inductionOn with
      | tmul c y =>
        obtain ⟨f, hf⟩ := (mem_degOneGrading_one_iff_sum ℝ 6 y).mp y.2
        rw [Submodule.coe_toBaseChange_tmul, hf, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum, Finset.sum_eq_single i]
        · simp only [complexCoord_tmul, LinearMap.map_smul, smul_eq_mul,
            ← stdExteriorBasis_singleton ℝ 6, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_same, mul_one]
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
            Complex.real_smul, mul_comm, smul_eq_mul, mul_one, stdExteriorBasis_singleton]
          rfl
        · intro a _ hai
          simp only [complexCoord_tmul, LinearMap.map_smul, smul_eq_mul,
            ← stdExteriorBasis_singleton ℝ 6, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply,
            ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.singleton_inj.mp h) hai),
            mul_zero, Complex.ofReal_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      | add x y ihx ihy =>
        rw [map_add, Submodule.coe_add]
        simp_rw [map_add, add_smul, Finset.sum_add_distrib]
        rw [← ihx (Submodule.toBaseChange ℂ _ x).2, ← ihy (Submodule.toBaseChange ℂ _ y).2]
    have hker1 : ∀ x ∈ (degOneGrading ℝ 6 1).baseChange ℂ,
        iwasawaDiff.baseChange ℂ x = 0 → complexCoord {4} x = 0 ∧ complexCoord {5} x = 0 := by
      intro x hx hdx
      rw [hdeg1_coords x hx] at hdx
      simp only [Fin.sum_univ_six, map_add, map_smul, LinearMap.baseChange_tmul,
        iwasawaDiff_gen, iwasawaDGen] at hdx
      dsimp only [iwasawaGen] at hdx
      rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3)] at hdx
      constructor
      · have h := congrArg (complexCoord {0, 2}) hdx
        simpa [show ({1, 3} : Finset (Fin 6)) ≠ {0, 2} by decide,
          show ({1, 2} : Finset (Fin 6)) ≠ {0, 2} by decide,
          show ({0, 3} : Finset (Fin 6)) ≠ {0, 2} by decide] using h
      · have h := congrArg (complexCoord {1, 2}) hdx
        simpa [show ({0, 2} : Finset (Fin 6)) ≠ {1, 2} by decide,
          show ({1, 3} : Finset (Fin 6)) ≠ {1, 2} by decide,
          show ({0, 3} : Finset (Fin 6)) ≠ {1, 2} by decide] using h
    have hdu0 : iwasawaDiff.baseChange ℂ u = 0 := by
      rw [hdu, iwasawaHolForm_sq_zero, smul_zero]
    have hv' : iwasawaDiff.baseChange ℂ (v + iwasawaHolForm 2) = 0 := by
      rw [map_add, hdv, iwasawaHolForm_d_two, show (1 : ℤ).negOnePow = -1 by decide,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        neg_add_cancel]
    have hv_45 := hker1 (v + iwasawaHolForm 2) (add_mem hv_mem (iwasawaHolForm_mem_one 2)) hv'
    have hbdry_04 : ∀ y : ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ),
        complexCoord {0, 4} (iwasawaDiff.baseChange ℂ y) = 0 := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul c x =>
        rw [LinearMap.baseChange_tmul, complexCoord_tmul]
        have h0 := coord_eq_zero_of_mem_upwardClosedBasisSpan ℝ 6
          (by decide : ¬ iwasawaLowFinset {0, 4}) (iwasawaDiff_mem_low x)
        simp [h0]
      | add x y hx hy => simp [map_add, hx, hy]
    have hcoord_coc : complexCoord {0, 4}
        (iwasawaComplexDG.tripleMasseyCocycle 1 1
          (iwasawaHolForm 0) (iwasawaHolForm 1) u v) = 1 := by
      have hne04 : ∀ s : Finset (Fin 6), s ≠ {0, 4} →
          (((stdExteriorBasis ℝ 6).coord {0, 4} (stdExteriorBasis ℝ 6 s) : ℝ) : ℂ) = 0 := by
        intro s hs
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Complex.ofReal_zero]
      have heq04 :
          (((stdExteriorBasis ℝ 6).coord {0, 4} (stdExteriorBasis ℝ 6 {0, 4}) : ℝ) : ℂ) = 1 := by
        simp
      have h_u04 : complexCoord {0, 4} (u * iwasawaHolForm 1) = 0 := by
        rw [hdeg1_coords u hu_mem, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [smul_mul_assoc, map_smul]
        suffices hzero : complexCoord {0, 4}
            (((1 : ℂ) ⊗ₜ[ℝ] iwasawaGen i) * iwasawaHolForm 1) = 0 by
          rw [hzero, smul_zero]
        rw [iwasawaHolForm_one]
        dsimp only [iwasawaGen]
        simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
          complexCoord_tmul]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
            extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3),
            hne04 _ (by decide), hne04 _ (by decide)]
          ring
        · rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2),
            extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
            hne04 _ (by decide), hne04 _ (by decide)]
          ring
        · rw [extGen_mul_self ℝ 6 2, extGen_mul_extGen_of_lt ℝ 6 (by decide : (2 : Fin 6) < 3),
            map_zero, Complex.ofReal_zero, hne04 _ (by decide)]
          ring
        · rw [extGen_mul_swap ℝ 6 3 2, extGen_mul_extGen_of_lt ℝ 6 (by decide : (2 : Fin 6) < 3),
            extGen_mul_self ℝ 6 3, map_neg, map_zero, Complex.ofReal_neg, Complex.ofReal_zero,
            hne04 _ (by decide)]
          ring
        · rw [extGen_mul_swap ℝ 6 4 2, extGen_mul_extGen_of_lt ℝ 6 (by decide : (2 : Fin 6) < 4),
            extGen_mul_swap ℝ 6 4 3, extGen_mul_extGen_of_lt ℝ 6 (by decide : (3 : Fin 6) < 4),
            map_neg, map_neg, Complex.ofReal_neg, Complex.ofReal_neg,
            hne04 _ (by decide), hne04 _ (by decide)]
          ring
        · rw [extGen_mul_swap ℝ 6 5 2, extGen_mul_extGen_of_lt ℝ 6 (by decide : (2 : Fin 6) < 5),
            extGen_mul_swap ℝ 6 5 3, extGen_mul_extGen_of_lt ℝ 6 (by decide : (3 : Fin 6) < 5),
            map_neg, map_neg, Complex.ofReal_neg, Complex.ofReal_neg,
            hne04 _ (by decide), hne04 _ (by decide)]
          ring
      have hv4 : complexCoord {4} v = -1 := by
        have h := hv_45.1
        rw [iwasawaHolForm_two, map_add, map_add, complexCoord_tmul, complexCoord_tmul] at h
        dsimp only [iwasawaGen] at h
        rw [← stdExteriorBasis_singleton ℝ 6 4, ← stdExteriorBasis_singleton ℝ 6 5] at h
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          Finsupp.single_apply, show ({5} : Finset (Fin 6)) ≠ {4} by decide, ↓reduceIte] at h
        norm_num at h
        linear_combination h
      have hv5 : complexCoord {5} v = -Complex.I := by
        have h := hv_45.2
        rw [iwasawaHolForm_two, map_add, map_add, complexCoord_tmul, complexCoord_tmul] at h
        dsimp only [iwasawaGen] at h
        rw [← stdExteriorBasis_singleton ℝ 6 4, ← stdExteriorBasis_singleton ℝ 6 5] at h
        simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          Finsupp.single_apply, show ({4} : Finset (Fin 6)) ≠ {5} by decide, ↓reduceIte] at h
        norm_num at h
        linear_combination h
      have h_v04 : complexCoord {0, 4} (iwasawaHolForm 0 * v) = -1 := by
        rw [hdeg1_coords v hv_mem, Finset.mul_sum, map_sum, Fin.sum_univ_six]
        simp only [mul_smul_comm, map_smul, hv4, hv5, iwasawaHolForm_zero]
        dsimp only [iwasawaGen]
        simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, complexCoord_tmul,
          extGen_mul_self ℝ 6 0, extGen_mul_self ℝ 6 1, map_zero]
        rw [extGen_mul_swap ℝ 6 1 0,
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 4),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 4),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 5),
          extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 5),
          map_neg, Complex.ofReal_neg, Complex.ofReal_zero, heq04,
          hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide),
          hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide), hne04 _ (by decide)]
        ring
      simp only [TauCeti.IsDGAlgebra.tripleMasseyCocycle_def, map_add, map_smul,
        show (1 : ℤ).negOnePow = -1 by decide,
        show ((1 : ℤ) + 1 - 1).negOnePow = -1 by decide, h_v04, h_u04]
      norm_num
    have hzero := hbdry_04 Ψ
    rw [hΨ, hcoord_coc] at hzero
    exact one_ne_zero hzero

end IwasawaModel

end Papers.arxiv_2304_10296
