module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.BoxDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# The Main Identity Expressing Point Discrepancy via Sub-Torus Means

Using the cube-vertex alternant operator $f^{(\mathrm{alt})}(X \mid Y_J)$ and the sawtooth
decomposition $\chi(x, y) = y + \omega(x) - \omega(x - y)$ with $\omega(x) = \frac{1}{2} - \{x\}$,
this module establishes the Main Identity expressing $L(X, Y)$ in terms of the alternants of the
sub-torus means $\lambda_J$:
$$L(X, Y) = \sum_{J \subseteq [d]} v_{J^c}(Y)\, \lambda_J^{(\mathrm{alt})}(X \mid Y_J).$$

## Main declarations

* `Papers.arxiv_2309_01547.cubeVertexShift`, `Papers.arxiv_2309_01547.alternant`,
  `Papers.arxiv_2309_01547.alternant_eq_sum_powerset`,
  `Papers.arxiv_2309_01547.alternant_prod`,
  `Papers.arxiv_2309_01547.alternant_prod_eq_prod_singleton`,
  `Papers.arxiv_2309_01547.alternant_prod_eq_zero_of_const`:
  cube-vertex shifts, the alternant operator $f^{(\mathrm{alt})}(X \mid Y_J)$, and factorization
  and vanishing for separable products.
* `Papers.arxiv_2309_01547.sawtooth`, `Papers.arxiv_2309_01547.partialSawtooth`,
  `Papers.arxiv_2309_01547.fractBoxInd_eq_sub_fract_add_fract`,
  `Papers.arxiv_2309_01547.fractBoxInd_eq_add_sawtooth_sub`,
  `Papers.arxiv_2309_01547.partialPointMean_eq_sum_partialSawtooth`,
  `Papers.arxiv_2309_01547.alternant_partialPointMean_eq_alternant_partialSawtooth`,
  `Papers.arxiv_2309_01547.pointDiscrepancy_eq_sum_alternant_partialPointMean`:
  the sawtooth function $\omega(x) = \frac{1}{2} - \{x\}$, partial sawtooth products $\omega_J(X)$,
  decomposition of $\chi(x, y)$ and $\lambda_J(X)$, equality of alternants
  $\lambda_J^{(\mathrm{alt})} = \omega_J^{(\mathrm{alt})}$, and the Main Identity.

## Source correspondence

Formalizes lines 195–284 of M. M. Skriganov, *Discrepancies and their means*, `arXiv:2309.01547v1`:
* `\label{eq:7}` (Definition, lines 195–210): `cubeVertexShift`, `alternant`,
  `alternant_eq_sum_powerset`.
* `\label{eq:8}` (Remark, lines 213–222): `alternant_prod`, `alternant_prod_eq_prod_singleton`,
  `alternant_prod_eq_zero_of_const`.
* `\label{eq:9}` (Theorem (Main Identity), lines 224–231):
  `pointDiscrepancy_eq_sum_alternant_partialPointMean`.
* `\label{eq:10}`–`\label{eq:13}` (Proof of Main Identity, lines 234–284): `sawtooth`,
  `integral_Icc_sawtooth`, `partialSawtooth`, `fractBoxInd_eq_sub_fract_add_fract`,
  `fractBoxInd_eq_add_sawtooth_sub`, `partialPointMean_eq_sum_partialSawtooth`,
  `alternant_partialPointMean_eq_alternant_partialSawtooth`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 3. Cube-Vertex Shifts and the Alternant Operator -/

/-- Shifted point $(X_J - \Theta_J \cdot Y_J, X_{J^c}) \in \mathbb{R}^d$ associated to a vertex
$\theta \in \{0, 1\}^J$ of the unit cube $\mathbb{K}^{|J|}$. -/
def cubeVertexShift {d : ℕ} (J : Finset (Fin d)) (θ : J → Fin 2) (X Y : Fin d → ℝ) :
    Fin d → ℝ :=
  fun j ↦ if hj : j ∈ J then X j - ((θ ⟨j, hj⟩).val : ℝ) * Y j else X j

/-- Unfolds `cubeVertexShift`. -/
theorem cubeVertexShift_def {d : ℕ} (J : Finset (Fin d)) (θ : J → Fin 2) (X Y : Fin d → ℝ) :
    cubeVertexShift J θ X Y =
      fun j ↦ if hj : j ∈ J then X j - ((θ ⟨j, hj⟩).val : ℝ) * Y j else X j := rfl

/-- At a coordinate $j \in J$, `cubeVertexShift J θ X Y j` shifts $X_j$ by $-\theta_j Y_j$. -/
@[simp, grind =] theorem cubeVertexShift_of_mem {d : ℕ} {J : Finset (Fin d)} (θ : J → Fin 2)
    (X Y : Fin d → ℝ) {j : Fin d} (hj : j ∈ J) :
    cubeVertexShift J θ X Y j = X j - ((θ ⟨j, hj⟩).val : ℝ) * Y j :=
  dite_eq_left hj

/-- At a coordinate $j \notin J$, `cubeVertexShift J θ X Y j` leaves $X_j$ unchanged. -/
@[simp, grind =] theorem cubeVertexShift_of_notMem {d : ℕ} {J : Finset (Fin d)} (θ : J → Fin 2)
    (X Y : Fin d → ℝ) {j : Fin d} (hj : j ∉ J) :
    cubeVertexShift J θ X Y j = X j :=
  dite_eq_right hj

/-- Cube-vertex alternant $f^{(\mathrm{alt})}(X \mid Y_J) = \sum_{\theta \in \{0, 1\}^J}
(-1)^{\sum_{j \in J} \theta_j} f(X_J - \theta \cdot Y_J, X_{J^c})$. -/
def alternant {d : ℕ} (J : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (X Y : Fin d → ℝ) : ℝ :=
  ∑ θ : J → Fin 2, (-1 : ℝ) ^ (∑ j : J, (θ j).val) * f (cubeVertexShift J θ X Y)

/-- Unfolds `alternant`. -/
theorem alternant_def {d : ℕ} (J : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ) (X Y : Fin d → ℝ) :
    alternant J f X Y =
      ∑ θ : J → Fin 2, (-1 : ℝ) ^ (∑ j : J, (θ j).val) * f (cubeVertexShift J θ X Y) := rfl

/-- On the empty coordinate set, `alternant ∅ f X Y` evaluates `f` at `X`. -/
@[simp, grind =] theorem alternant_empty {d : ℕ} (f : (Fin d → ℝ) → ℝ) (X Y : Fin d → ℝ) :
    alternant ∅ f X Y = f X := by
  rw [alternant_def, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_mul]
  congr 1

/-- Additivity of `alternant J · X Y` with respect to the function argument. -/
theorem alternant_add {d : ℕ} (J : Finset (Fin d)) (f g : (Fin d → ℝ) → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ f Z + g Z) X Y = alternant J f X Y + alternant J g X Y := by
  simp_rw [alternant_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `alternant J · X Y` under subtraction. -/
theorem alternant_sub {d : ℕ} (J : Finset (Fin d)) (f g : (Fin d → ℝ) → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ f Z - g Z) X Y = alternant J f X Y - alternant J g X Y := by
  simp_rw [alternant_def, mul_sub, Finset.sum_sub_distrib]

/-- Homogeneity of `alternant J · X Y` under scalar multiplication. -/
theorem alternant_const_mul {d : ℕ} (J : Finset (Fin d)) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ c * f Z) X Y = c * alternant J f X Y := by
  rw [alternant_def, alternant_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `alternant J · X Y` over finite sums. -/
theorem alternant_finset_sum {d : ℕ} {ι : Type*} (J : Finset (Fin d)) (s : Finset ι)
    (f : ι → (Fin d → ℝ) → ℝ) (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ ∑ i ∈ s, f i Z) X Y = ∑ i ∈ s, alternant J (f i) X Y := by
  simp_rw [alternant_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- `alternant J f X Y` depends on $Y$ only through its coordinates in $J$. -/
theorem alternant_congr_Y {d : ℕ} {J : Finset (Fin d)} (f : (Fin d → ℝ) → ℝ)
    (X : Fin d → ℝ) {Y₁ Y₂ : Fin d → ℝ} (hY : ∀ j ∈ J, Y₁ j = Y₂ j) :
    alternant J f X Y₁ = alternant J f X Y₂ := by
  rw [alternant_def, alternant_def]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hshift : cubeVertexShift J θ X Y₁ = cubeVertexShift J θ X Y₂ := by
    ext j
    by_cases hj : j ∈ J
    · simp [hj, hY j hj]
    · simp [hj]
  rw [hshift]

/-- Rewrites `alternant J f X Y` as an alternating sum over subsets $S \subseteq J$. -/
theorem alternant_eq_sum_powerset {d : ℕ} (J : Finset (Fin d)) (f : (Fin d → ℝ) → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J f X Y =
      ∑ S ∈ J.powerset, (-1 : ℝ) ^ S.card * f (fun j ↦ if j ∈ S then X j - Y j else X j) := by
  classical
  rw [alternant_def]
  refine Finset.sum_bij
    (fun (θ : J → Fin 2) _ ↦
      (Finset.univ.filter fun j : J ↦ θ j = 1).map (Function.Embedding.subtype (· ∈ J)))
    (fun θ _ ↦ Finset.mem_powerset.mpr fun j hj ↦ by
      rcases Finset.mem_map.mp hj with ⟨k, _, rfl⟩
      exact k.2)
    (fun θ₁ _ θ₂ _ hEq ↦ by
      ext j
      have hmem : (⟨j.1, j.2⟩ : J) ∈ Finset.univ.filter (fun k : J ↦ θ₁ k = 1) ↔
          (⟨j.1, j.2⟩ : J) ∈ Finset.univ.filter (fun k : J ↦ θ₂ k = 1) := by
        rw [← Finset.mem_map' (Function.Embedding.subtype (· ∈ J)), hEq,
          Finset.mem_map' (Function.Embedding.subtype (· ∈ J))]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases h1 : θ₁ j with ⟨v₁, hv₁⟩
      rcases h2 : θ₂ j with ⟨v₂, hv₂⟩
      rw [h1, h2] at hmem
      interval_cases v₁ <;> interval_cases v₂ <;> simp_all)
    (fun S hS ↦ by
      refine ⟨fun j ↦ if j.1 ∈ S then 1 else 0, Finset.mem_univ _, ?_⟩
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      constructor
      · rintro ⟨k, hk, hite, rfl⟩
        by_cases hkS : k ∈ S
        · exact hkS
        · simp [hkS] at hite
      · intro hjS
        exact ⟨j, Finset.mem_powerset.mp hS hjS, by simp [hjS], rfl⟩)
    (fun θ _ ↦ by
      have hcard : ((Finset.univ.filter fun j : J ↦ θ j = 1).map
          (Function.Embedding.subtype (· ∈ J))).card = ∑ j : J, (θ j).val := by
        rw [Finset.card_map, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases θ j with ⟨v, hv⟩
        interval_cases v <;> simp
      have harg : cubeVertexShift J θ X Y =
          fun j ↦ if j ∈ (Finset.univ.filter fun k : J ↦ θ k = 1).map
              (Function.Embedding.subtype (· ∈ J)) then X j - Y j else X j := by
        ext j
        by_cases hj : j ∈ J
        · have hmem : j ∈ (Finset.univ.filter fun k : J ↦ θ k = 1).map
              (Function.Embedding.subtype (· ∈ J)) ↔ θ ⟨j, hj⟩ = 1 := by
            simp [Subtype.exists, hj]
          rw [cubeVertexShift_of_mem θ X Y hj, if_congr hmem rfl rfl]
          rcases θ ⟨j, hj⟩ with ⟨v, hv⟩
          interval_cases v <;> simp
        · simp [hj]
      rw [hcard, harg])

/-- For a separable product $Z \mapsto \prod_{j \in J} g_j(Z_j)$, the alternant over $J$ factors as
$\prod_{j \in J} (g_j(X_j) - g_j(X_j - Y_j))$. -/
theorem alternant_prod {d : ℕ} (J : Finset (Fin d)) (g : Fin d → ℝ → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ ∏ j ∈ J, g j (Z j)) X Y =
      ∏ j ∈ J, (g j (X j) - g j (X j - Y j)) := by
  rw [alternant_def, ← Finset.prod_coe_sort J (fun j ↦ g j (X j) - g j (X j - Y j))]
  have h1d (j : J) : g j.1 (X j.1) - g j.1 (X j.1 - Y j.1) =
      ∑ t : Fin 2, (-1 : ℝ) ^ t.val * g j.1 (X j.1 - (t.val : ℝ) * Y j.1) := by
    rw [Fin.sum_univ_two]
    simp
    ring
  simp_rw [h1d]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [← Finset.prod_coe_sort J (fun j ↦ g j (cubeVertexShift J θ X Y j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [cubeVertexShift_of_mem θ X Y j.2]

/-- The alternant of a separable product over $J$ equals the product of the singleton alternants
$\prod_{j \in J} g_j^{(\mathrm{alt})}(X_j \mid Y_j)$. -/
theorem alternant_prod_eq_prod_singleton {d : ℕ} (J : Finset (Fin d)) (g : Fin d → ℝ → ℝ)
    (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ ∏ j ∈ J, g j (Z j)) X Y =
      ∏ j ∈ J, alternant {j} (fun Z ↦ g j (Z j)) X Y := by
  rw [alternant_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simpa using (alternant_prod {j} g X Y).symm

/-- If at least one factor $g_{j_0}$ ($j_0 \in J$) of a separable product is constant, then its
alternant over $J$ vanishes. -/
theorem alternant_prod_eq_zero_of_const {d : ℕ} {J : Finset (Fin d)} (g : Fin d → ℝ → ℝ)
    {j₀ : Fin d} (hj₀ : j₀ ∈ J) {c : ℝ} (hc : ∀ t : ℝ, g j₀ t = c) (X Y : Fin d → ℝ) :
    alternant J (fun Z ↦ ∏ j ∈ J, g j (Z j)) X Y = 0 := by
  rw [alternant_prod]
  exact Finset.prod_eq_zero hj₀ (by rw [hc, hc, sub_self])

/-! ### 4. Sawtooth Decomposition and the Main Identity -/

/-- Periodic sawtooth function $\omega(x) = \frac{1}{2} - \{x\}$. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  1 / 2 - Int.fract x

/-- Unfolds `sawtooth`. -/
theorem sawtooth_def (x : ℝ) : sawtooth x = 1 / 2 - Int.fract x := rfl

/-- Periodicity of `sawtooth` under integer shifts. -/
@[simp] theorem sawtooth_add_intCast (x : ℝ) (m : ℤ) :
    sawtooth (x + m) = sawtooth x := by
  simp [sawtooth_def, Int.fract_add_intCast]

/-- The integral of $\omega(x) = \frac{1}{2} - \{x\}$ over $[0, 1]$ vanishes. -/
theorem integral_Icc_sawtooth : ∫ x in Set.Icc (0 : ℝ) 1, sawtooth x = 0 := by
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, sawtooth x =
      ∫ x in Set.Ioo (0 : ℝ) 1, (1 / 2 - x) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [sawtooth_def, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- Partial sawtooth product $\omega_J(X)$, equal to $0$ when $J = \emptyset$ and
$\prod_{j \in J} \omega(x_j)$ when $J$ is nonempty. -/
noncomputable def partialSawtooth {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) : ℝ :=
  if J = ∅ then 0 else ∏ j ∈ J, sawtooth (X j)

/-- Unfolds `partialSawtooth`. -/
theorem partialSawtooth_def {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialSawtooth J X = if J = ∅ then 0 else ∏ j ∈ J, sawtooth (X j) := rfl

/-- On the empty coordinate set, `partialSawtooth ∅ X` vanishes identically. -/
@[simp, grind =] theorem partialSawtooth_empty {d : ℕ} (X : Fin d → ℝ) :
    partialSawtooth ∅ X = 0 :=
  ite_eq_left rfl

/-- On a nonempty coordinate subset $J$, `partialSawtooth J X` equals
$\prod_{j \in J} \omega(x_j)$. -/
theorem partialSawtooth_of_nonempty {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty)
    (X : Fin d → ℝ) :
    partialSawtooth J X = ∏ j ∈ J, sawtooth (X j) :=
  ite_eq_right hJ.ne_empty

/-- For every $y \in [0, 1]$ and $x \in \mathbb{R}$, the box indicator satisfies
$\chi(x, y) = y - \{x\} + \{x - y\}$. -/
theorem fractBoxInd_eq_sub_fract_add_fract {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    fractBoxInd x y = y - Int.fract x + Int.fract (x - y) := by
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  have hshift : x - y = (u - y) + (⌊x⌋ : ℝ) := by
    linarith [Int.fract_add_floor x]
  rw [hshift, Int.fract_add_intCast]
  by_cases h : u < y
  · rw [fractBoxInd_of_lt h]
    have hfl : ⌊u - y⌋ = -1 := by
      rw [Int.floor_eq_iff]
      exact ⟨by norm_num; linarith [hy.2], by norm_num; linarith⟩
    rw [Int.fract, hfl]
    push_cast
    ring
  · have hyu : y ≤ u := not_lt.mp h
    rw [fractBoxInd_of_le hyu, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1]⟩]
    ring

/-- Sawtooth decomposition $\chi(x, y) = y + \omega(x) - \omega(x - y)$ for all $y \in [0, 1]$
and $x \in \mathbb{R}$. -/
theorem fractBoxInd_eq_add_sawtooth_sub {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    fractBoxInd x y = y + sawtooth x - sawtooth (x - y) := by
  rw [fractBoxInd_eq_sub_fract_add_fract hy x, sawtooth_def, sawtooth_def]
  ring

/-- Expansion of the partial mean $\lambda_J(X)$ in terms of partial sawtooth products:
$\lambda_J(X) = \sum_{I \subseteq J} 2^{-|J \setminus I|} \omega_I(X)$. -/
theorem partialPointMean_eq_sum_partialSawtooth {d : ℕ} (J : Finset (Fin d)) (X : Fin d → ℝ) :
    partialPointMean J X =
      ∑ I ∈ J.powerset, ((2 : ℝ) ^ (J \ I).card)⁻¹ * partialSawtooth I X := by
  classical
  rw [partialPointMean_eq_prod_sub]
  have h1 : ∀ j : Fin d, 1 - Int.fract (X j) = sawtooth (X j) + (2 : ℝ)⁻¹ := fun j ↦ by
    rw [sawtooth_def]; ring
  simp_rw [h1]
  rw [Finset.prod_add (fun j ↦ sawtooth (X j)) (fun _ ↦ (2 : ℝ)⁻¹) J,
    ← Finset.add_sum_erase J.powerset _ (Finset.empty_mem_powerset J),
    ← Finset.add_sum_erase J.powerset _ (Finset.empty_mem_powerset J)]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, Finset.prod_const, inv_pow,
    partialSawtooth_empty, mul_zero, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hIne : I.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
  rw [partialSawtooth_of_nonempty hIne, mul_comm]

/-- Equality of alternants $\lambda_J^{(\mathrm{alt})}(X \mid Y_J) =
\omega_J^{(\mathrm{alt})}(X \mid Y_J)$ for every coordinate subset $J$. -/
theorem alternant_partialPointMean_eq_alternant_partialSawtooth {d : ℕ} (J : Finset (Fin d))
    (X Y : Fin d → ℝ) :
    alternant J (partialPointMean J) X Y = alternant J (partialSawtooth J) X Y := by
  classical
  by_cases hJ : J = ∅
  · subst hJ
    simp
  · have hfn : partialPointMean J =
        fun Z ↦ ∑ I ∈ J.powerset, ((2 : ℝ) ^ (J \ I).card)⁻¹ * partialSawtooth I Z :=
      funext (partialPointMean_eq_sum_partialSawtooth J)
    rw [hfn, alternant_finset_sum]
    simp_rw [alternant_const_mul]
    rw [Finset.sum_eq_single J]
    · simp
    · intro I hIJ hne
      rcases eq_or_ne I ∅ with rfl | hIne
      · simp [alternant_def]
      · have hI_sub : I ⊆ J := Finset.mem_powerset.mp hIJ
        obtain ⟨j₀, hj₀J, hj₀I⟩ :=
          Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hI_sub, hne⟩)
        have hprod : partialSawtooth I =
            fun Z : Fin d → ℝ ↦ ∏ j ∈ J, (if j ∈ I then sawtooth (Z j) else 1) := by
          ext Z
          rw [partialSawtooth_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hIne),
            Finset.prod_ite_mem, Finset.inter_eq_right.mpr hI_sub]
        rw [hprod,
          alternant_prod_eq_zero_of_const (fun j t ↦ if j ∈ I then sawtooth t else 1) hj₀J
            (c := 1) (fun _ ↦ ite_eq_right hj₀I) X Y,
          mul_zero]
    · intro hnotMem
      exact absurd (Finset.mem_powerset_self J) hnotMem

/-- **Main Identity**: for every $X \in \mathbb{R}^d$ and $Y \in [0, 1]^d$, the periodic
single-point discrepancy $L(X, Y)$ is expressed in terms of the alternants of its sub-torus mean
values by $L(X, Y) = \sum_{J \subseteq [d]} v_{J^c}(Y)\, \lambda_J^{(\mathrm{alt})}(X \mid Y_J)$. -/
theorem pointDiscrepancy_eq_sum_alternant_partialPointMean {d : ℕ} (X : Fin d → ℝ)
    {Y : Fin d → ℝ} (hY : Y ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    pointDiscrepancy X Y =
      ∑ J : Finset (Fin d),
        partialBoxVol Jᶜ Y * alternant J (partialPointMean J) X Y := by
  classical
  rw [pointDiscrepancy_def, boxInd_def, partialBoxInd_def, boxVol_def, partialBoxVol_def]
  have hchi (j : Fin d) :
      fractBoxInd (X j) (Y j) = (sawtooth (X j) - sawtooth (X j - Y j)) + Y j := by
    rw [fractBoxInd_eq_add_sawtooth_sub ⟨hY.1 j, hY.2 j⟩ (X j)]
    ring
  simp_rw [hchi]
  rw [Finset.prod_add (fun j ↦ sawtooth (X j) - sawtooth (X j - Y j)) Y Finset.univ,
    Finset.powerset_univ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d))),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin d)))]
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left,
    alternant_empty, partialPointMean_empty, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
  have hsaw : partialSawtooth J = fun Z : Fin d → ℝ ↦ ∏ j ∈ J, sawtooth (Z j) :=
    funext (partialSawtooth_of_nonempty hJne)
  rw [alternant_partialPointMean_eq_alternant_partialSawtooth, hsaw, alternant_prod,
    partialBoxVol_def, Finset.compl_eq_univ_sdiff, mul_comm]


end Papers.arxiv_2309_01547
