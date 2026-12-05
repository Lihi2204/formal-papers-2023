

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multiple Cube Integrals, Rational Deformations, and Limiting Bounds

Multiple cube integrals on $[0, 1]^N$, the rational deformation $T_n(k)$ and its limit
$\eta_n(k)$ for arXiv:2309.10259v1, the cube integral representation of multiple zeta-star
values, and the factorial/exponential cube bound (Lemma 3.1).

## Main declarations

- `MultipleZeta.RationalDeformation.box`, `MultipleZeta.RationalDeformation.boxIntegral`,
  `MultipleZeta.RationalDeformation.boxIntegral_cast`,
  `MultipleZeta.RationalDeformation.boxIntegral_castAdd`,
  `MultipleZeta.RationalDeformation.prefixSum`, `MultipleZeta.RationalDeformation.subProd`:
  unit cubes, cube integrals, prefix sums, and prefix products.
- `MultipleZeta.RationalDeformation.geomTailSum`,
  `MultipleZeta.RationalDeformation.rationalDeformIntegrand`,
  `MultipleZeta.RationalDeformation.rationalDeform`,
  `MultipleZeta.RationalDeformation.rationalDeformRat`: rational deformation $T_n(k)$.
- `MultipleZeta.RationalDeformation.multipleZetaStar_eq_integral`,
  `MultipleZeta.RationalDeformation.tendsto_rationalDeform_eq_multipleZetaStar`: cube integral
  representation and convergence of $T_n(k)$ to $\zeta^\star(k)$.
- `MultipleZeta.RationalDeformation.boxIntegral_subProd_prod_lt`,
  `MultipleZeta.RationalDeformation.rationalDeform_lt_append_singleton`,
  `MultipleZeta.RationalDeformation.rationalDeform_strictMono_prefix`,
  `MultipleZeta.RationalDeformation.rationalDeform_le_replicate_one`,
  `MultipleZeta.RationalDeformation.rationalDeform_replicate_one_le`,
  `MultipleZeta.RationalDeformation.eta`,
  `MultipleZeta.RationalDeformation.tendsto_rationalDeform_eta`,
  `MultipleZeta.RationalDeformation.eta_eq_iSup`,
  `MultipleZeta.RationalDeformation.one_lt_eta`,
  `MultipleZeta.RationalDeformation.eta_le_one_add_mul_exp`: factorial/exponential cube bound
  (Lemma 3.1), prefix monotonicity/bounds, and limiting functional $\eta_n(k)$.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 103--153 and
Section 3, lines 193--246 and 412--429, including Theorem 1.1 and Lemma 3.1).
-/

@[expose] public section

open Filter Finset MeasureTheory MultipleZeta Set
open scoped Topology

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

section CubeIntegrals

/-- The $N$-dimensional closed unit cube $[0, 1]^N \subset \mathbb{R}^N$. -/
def box (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional characterization of `box`. -/
theorem box_def (N : ℕ) : box N = Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_box_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ box N ↔ ∀ i : Fin N, x i ∈ Set.Icc (0 : ℝ) 1 := by
  simp [box_def, Pi.le_def, forall_and]

/-- The closed unit cube $[0, 1]^N$ is measurable. -/
lemma measurableSet_box (N : ℕ) : MeasurableSet (box N) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The closed unit cube $[0, 1]^N$ is compact. -/
lemma isCompact_box (N : ℕ) : IsCompact (box N) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The closed unit cube $[0, 1]^N$ is nonempty. -/
lemma box_nonempty (N : ℕ) : (box N).Nonempty :=
  ⟨0, mem_box_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

@[simp]
lemma volume_box (N : ℕ) : volume (box N) = 1 := by
  rw [box_def, volume_pi_pi]
  simp [Real.volume_Icc]

/-- The multiple integral $\int_{[0, 1]^N} \varphi(x)\,dx$ over the $N$-dimensional unit cube. -/
noncomputable def boxIntegral (N : ℕ) (φ : (Fin N → ℝ) → ℝ) : ℝ :=
  ∫ x in box N, φ x

/-- Definitional characterization of `boxIntegral`. -/
theorem boxIntegral_def (N : ℕ) (φ : (Fin N → ℝ) → ℝ) :
    boxIntegral N φ = ∫ x in box N, φ x := rfl

/-- The $m$-th prefix sum $k_0 + \cdots + k_{m-1}$ of an index list $k$. -/
def prefixSum (k : List ℕ) (m : ℕ) : ℕ :=
  (k.take m).sum

/-- Definitional characterization of `prefixSum`. -/
theorem prefixSum_def (k : List ℕ) (m : ℕ) : prefixSum k m = (k.take m).sum := rfl

@[simp, grind =]
lemma prefixSum_zero (k : List ℕ) : prefixSum k 0 = 0 := by simp [prefixSum_def]

@[simp, grind =]
lemma prefixSum_cons_succ (a : ℕ) (ks : List ℕ) (m : ℕ) :
    prefixSum (a :: ks) (m + 1) = a + prefixSum ks m := by simp [prefixSum_def]

/-- Monotonicity of `prefixSum k` in the prefix length. -/
lemma prefixSum_mono (k : List ℕ) {m n : ℕ} (hmn : m ≤ n) :
    prefixSum k m ≤ prefixSum k n := by
  obtain ⟨t, ht⟩ := List.take_prefix_take_left (l := k) hmn
  have hsum := congrArg List.sum ht
  rw [List.sum_append] at hsum
  rw [prefixSum_def, prefixSum_def, ← hsum]; exact Nat.le_add_right _ _

/-- Every prefix sum of `k` is bounded above by `k.sum`. -/
lemma prefixSum_le_sum (k : List ℕ) (m : ℕ) : prefixSum k m ≤ k.sum := by
  obtain ⟨t, ht⟩ := List.take_prefix m k
  have hsum := congrArg List.sum ht
  rw [List.sum_append] at hsum
  rw [prefixSum_def, ← hsum]; exact Nat.le_add_right _ _

@[simp]
lemma prefixSum_eq_sum_of_le (k : List ℕ) {m : ℕ} (hm : k.length ≤ m) :
    prefixSum k m = k.sum := by simp [prefixSum_def, List.take_of_length_le hm]

/-- The prefix coordinate product $\prod_{i < m} x_i$ on `Fin N → ℝ`. -/
def subProd {N : ℕ} (x : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∏ i : Fin N, if i.1 < m then x i else 1

/-- Definitional characterization of `subProd`. -/
theorem subProd_def {N : ℕ} (x : Fin N → ℝ) (m : ℕ) :
    subProd x m = ∏ i : Fin N, if i.1 < m then x i else 1 := rfl

@[simp, grind =]
lemma subProd_zero {N : ℕ} (x : Fin N → ℝ) : subProd x 0 = 1 := by simp [subProd_def]

/-- When `N ≤ m`, `subProd x m` equals the full product $\prod_i x_i$. -/
lemma subProd_eq_prod_of_le {N : ℕ} (x : Fin N → ℝ) {m : ℕ} (hm : N ≤ m) :
    subProd x m = ∏ i : Fin N, x i :=
  Finset.prod_congr rfl fun i _ ↦ by simp [lt_of_lt_of_le i.isLt hm]

/-- For `m ≤ a`, `subProd (Fin.append x y) m` depends only on the first block `x`. -/
lemma subProd_append_le {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) {m : ℕ} (hm : m ≤ a) :
    subProd (Fin.append x y) m = subProd x m := by
  rw [subProd_def, subProd_def, Fin.prod_univ_add]
  have h1 : (∏ i : Fin a, if (Fin.castAdd b i).1 < m then Fin.append x y (Fin.castAdd b i)
      else 1) = ∏ i : Fin a, if i.1 < m then x i else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
  have h2 : (∏ i : Fin b, if (Fin.natAdd a i).1 < m then Fin.append x y (Fin.natAdd a i)
      else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [show ¬ a + i.1 < m by omega]
  rw [h1, h2, mul_one]

/-- Prefix product of a concatenated tuple splits multiplicatively at `a + m`. -/
lemma subProd_append_add {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) (m : ℕ) :
    subProd (Fin.append x y) (a + m) = subProd x a * subProd y m := by
  rw [subProd_def, subProd_def, subProd_def, Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_right])
  have hlt : (Fin.castAdd b i).1 < a + m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a m)
  split_ifs <;> simp_all [Fin.append_left]

private lemma subProd_cast {M N : ℕ} (h : M = N) (x : Fin N → ℝ) (m : ℕ) :
    subProd (fun i ↦ x (Fin.cast h i)) m = subProd x m := by subst h; rfl

private lemma subProd_castAdd {a b : ℕ} (z : Fin (a + b) → ℝ) {m : ℕ} (hm : m ≤ a) :
    subProd (fun i ↦ z (Fin.castAdd b i)) m = subProd z m := by
  rw [subProd_def, subProd_def, Fin.prod_univ_add]
  have h2 : (∏ i : Fin b, if (Fin.natAdd a i).1 < m then z (Fin.natAdd a i) else 1) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [show ¬ a + i.1 < m by omega]
  rw [h2, mul_one]; rfl

/-- Nonnegativity of `subProd x m` on the closed unit cube. -/
lemma subProd_nonneg_of_mem_box {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ box N) (m : ℕ) :
    0 ≤ subProd x m :=
  Finset.prod_nonneg fun i _ ↦ by
    split_ifs <;> [exact (mem_box_iff.mp hx i).1; exact zero_le_one]

/-- Upper bound `subProd x m ≤ 1` on the closed unit cube. -/
lemma subProd_le_one_of_mem_box {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ box N) (m : ℕ) :
    subProd x m ≤ 1 :=
  Finset.prod_le_one₀
    (fun i _ ↦ by split_ifs <;> [exact (mem_box_iff.mp hx i).1; exact zero_le_one])
    (fun i _ ↦ by split_ifs <;> [exact (mem_box_iff.mp hx i).2; exact le_rfl])

/-- Antitonicity of `subProd x m` in `m` on the closed unit cube. -/
lemma subProd_antitone_in_idx {N : ℕ} {x : Fin N → ℝ} (hx : x ∈ box N) {m n : ℕ}
    (hmn : m ≤ n) : subProd x n ≤ subProd x m := by
  refine Finset.prod_le_prod₀
    (fun i _ ↦ by split_ifs <;> [exact (mem_box_iff.mp hx i).1; exact zero_le_one])
    fun i _ ↦ ?_
  by_cases hn : i.1 < n <;> by_cases hm : i.1 < m
  · simp [hn, hm]
  · simp [hn, hm, (mem_box_iff.mp hx i).2]
  · exact absurd (lt_of_lt_of_le hm hmn) hn
  · simp [hn, hm]

/-- Continuity of the prefix coordinate product `subProd · m`. -/
@[continuity, fun_prop]
lemma continuous_subProd (N m : ℕ) : Continuous (fun x : Fin N → ℝ ↦ subProd x m) := by
  have h : (fun x : Fin N → ℝ ↦ subProd x m) =
      fun x ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < m), x i := by
    ext x; simp [subProd_def, Finset.prod_filter]
  rw [h]; fun_prop

@[simp]
theorem boxIntegral_zero (φ : (Fin 0 → ℝ) → ℝ) : boxIntegral 0 φ = φ Fin.elim0 := by
  have hbox : box 0 = Set.univ := Set.eq_univ_of_forall fun x ↦ mem_box_iff.mpr fun i ↦ i.elim0
  have hconst : ∫ x : Fin 0 → ℝ, φ x = ∫ _ : Fin 0 → ℝ, φ Fin.elim0 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by congr 1; exact Subsingleton.elim _ _)
  rw [boxIntegral_def, hbox, Measure.restrict_univ, hconst, integral_const, measureReal_def,
    show (volume (Set.univ : Set (Fin 0 → ℝ))) = 1 by rw [← hbox, volume_box]]
  simp

/-- Evaluating a $1$-dimensional cube integral as an interval integral on $[0, 1]$. -/
theorem boxIntegral_one (φ : (Fin 1 → ℝ) → ℝ) :
    boxIntegral 1 φ = ∫ x in (0 : ℝ)..1, φ (fun _ ↦ x) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm
  have hpre : e.symm ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1) = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp [e]
  have hae : box 1 =ᵐ[volume] Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1 := by
    rw [box_def]
    show Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) =ᵐ[volume]
        Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1
    rw [Set.pi_univ_Icc]; exact Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [boxIntegral_def, setIntegral_congr_set hae,
    ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding φ
      (Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) 1), hpre,
    intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by congr 1

@[simp]
theorem boxIntegral_const (N : ℕ) (c : ℝ) : boxIntegral N (fun _ ↦ c) = c := by
  simp [boxIntegral_def, measureReal_def]

/-- Linearity of `boxIntegral` under addition of integrable functions. -/
theorem boxIntegral_add_fun {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box N)) (hψ : IntegrableOn ψ (box N)) :
    boxIntegral N (fun x ↦ φ x + ψ x) = boxIntegral N φ + boxIntegral N ψ := integral_add hφ hψ

/-- Linearity of `boxIntegral` under subtraction of integrable functions. -/
theorem boxIntegral_sub_fun {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box N)) (hψ : IntegrableOn ψ (box N)) :
    boxIntegral N (fun x ↦ φ x - ψ x) = boxIntegral N φ - boxIntegral N ψ := integral_sub hφ hψ

/-- Scalar homogeneity of `boxIntegral`. -/
theorem boxIntegral_smul (N : ℕ) (c : ℝ) (φ : (Fin N → ℝ) → ℝ) :
    boxIntegral N (fun x ↦ c • φ x) = c • boxIntegral N φ := integral_smul c φ

/-- Left scalar multiplication commutes with `boxIntegral`. -/
theorem boxIntegral_const_mul (N : ℕ) (c : ℝ) (φ : (Fin N → ℝ) → ℝ) :
    boxIntegral N (fun x ↦ c * φ x) = c * boxIntegral N φ := integral_const_mul c φ

/-- Right scalar multiplication commutes with `boxIntegral`. -/
theorem boxIntegral_mul_const (N : ℕ) (φ : (Fin N → ℝ) → ℝ) (c : ℝ) :
    boxIntegral N (fun x ↦ φ x * c) = boxIntegral N φ * c := integral_mul_const c φ

/-- Monotonicity of `boxIntegral` for integrable functions ordered on `[0, 1]^N`. -/
theorem boxIntegral_mono_on {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box N)) (hψ : IntegrableOn ψ (box N))
    (hle : ∀ x ∈ box N, φ x ≤ ψ x) : boxIntegral N φ ≤ boxIntegral N ψ :=
  setIntegral_mono_on hφ hψ (measurableSet_box N) hle

/-- Nonnegativity of `boxIntegral` for functions nonnegative on `[0, 1]^N`. -/
theorem boxIntegral_nonneg_of_nonneg {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hφ : ∀ x ∈ box N, 0 ≤ φ x) : 0 ≤ boxIntegral N φ :=
  setIntegral_nonneg (measurableSet_box N) hφ

/-- Pointwise agreement on `[0, 1]^N` implies equality of cube integrals. -/
theorem boxIntegral_congr_box {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (h : ∀ x ∈ box N, φ x = ψ x) : boxIntegral N φ = boxIntegral N ψ :=
  setIntegral_congr_fun (measurableSet_box N) h

/-- A continuous nonnegative function on `[0, 1]^N` that is strictly positive at some point has
strictly positive cube integral. -/
theorem boxIntegral_pos_of_continuousOn_nonneg_exists_pos {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hcont : ContinuousOn φ (box N)) (hnonneg : ∀ x ∈ box N, 0 ≤ φ x)
    (hpos : ∃ x ∈ box N, 0 < φ x) : 0 < boxIntegral N φ := by
  obtain ⟨x₀, hx₀, hφx₀⟩ := hpos
  let openBox : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hopen : IsOpen openBox := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hsub : openBox ⊆ box N := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
  obtain ⟨U, hU, hUopen, hx₀U⟩ := eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((hcont x₀ hx₀).eventually (Ioi_mem_nhds hφx₀)))
  have hne : (U ∩ openBox).Nonempty := by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUopen x₀ hx₀U
    let δ : ℝ := min (1 / 2) (r / 2)
    have hδpos : 0 < δ := lt_min (by norm_num) (half_pos hr)
    let y : Fin N → ℝ := fun i ↦ (1 - δ) * x₀ i + δ * (1 / 2)
    refine ⟨y, hrU (Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i ↦ ?_)), fun i _ ↦ ?_⟩
    · have hx₀i := mem_box_iff.mp hx₀ i
      rw [Real.dist_eq, show y i - x₀ i = δ * (1 / 2 - x₀ i) by dsimp [y]; ring,
        abs_mul, abs_of_pos hδpos]
      have habs : |1 / 2 - x₀ i| ≤ 1 / 2 :=
        abs_sub_le_iff.mpr ⟨by linarith [hx₀i.1], by linarith [hx₀i.2]⟩
      calc δ * |1 / 2 - x₀ i| ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left habs hδpos.le
        _ ≤ (r / 2) * (1 / 2) := by gcongr; exact min_le_right _ _
        _ < r := by linarith
    · have hx₀i := mem_box_iff.mp hx₀ i
      have hδle : δ ≤ 1 / 2 := min_le_left _ _
      have hnonneg1 : 0 ≤ (1 - δ) * x₀ i := mul_nonneg (by linarith) hx₀i.1
      have hle1 : (1 - δ) * x₀ i ≤ 1 - δ := mul_le_of_le_one_right (by linarith) hx₀i.2
      exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  rw [boxIntegral_def, integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' (measurableSet_box N)).mpr (ae_of_all _ hnonneg))
    (hcont.integrableOn_compact (isCompact_box N)),
    Measure.restrict_apply' (measurableSet_box N)]
  exact ((hUopen.inter hopen).measure_pos volume hne).trans_le
    (measure_mono fun y ⟨hyU, hyO⟩ ↦ ⟨ne_of_gt (hU y hyU (hsub hyO)), hsub hyO⟩)

private def finAppendEquiv (a b : ℕ) : (Fin a → ℝ) × (Fin b → ℝ) ≃ᵐ (Fin (a + b) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv)

private lemma finAppendEquiv_apply {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    finAppendEquiv a b (x, y) = Fin.append x y := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · change (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv)
      (Sum.elim x y) (finSumFinEquiv (Sum.inl j)) = Fin.append x y (Fin.castAdd b j)
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; simp [Fin.append_left]
  · change (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv)
      (Sum.elim x y) (finSumFinEquiv (Sum.inr j)) = Fin.append x y (Fin.natAdd a j)
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; simp [Fin.append_right]

private lemma volume_preserving_finAppendEquiv (a b : ℕ) :
    MeasurePreserving (finAppendEquiv a b) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (a + b) ↦ ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b ↦ ℝ))

private lemma preimage_finAppendEquiv_box (a b : ℕ) :
    finAppendEquiv a b ⁻¹' box (a + b) = box a ×ˢ box b := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_prod, mem_box_iff, finAppendEquiv_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd b i),
      fun i ↦ by simpa [Fin.append_right] using h (Fin.natAdd a i)⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
  exact Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hx j)
    (fun j ↦ by simpa [Fin.append_right] using hy j) i

/-- Fubini theorem splitting an $(a + b)$-dimensional cube integral into iterated $a$- and
$b$-dimensional cube integrals. -/
theorem boxIntegral_add {a b : ℕ} {φ : (Fin (a + b) → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box (a + b))) :
    boxIntegral (a + b) φ = boxIntegral a (fun x ↦ boxIntegral b (fun y ↦ φ (Fin.append x y))) := by
  let e := finAppendEquiv a b
  have hmp := volume_preserving_finAppendEquiv a b
  have hpre := preimage_finAppendEquiv_box a b
  have hint_comp : Integrable (fun z ↦ (box (a + b)).indicator φ (e z)) volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      ((integrable_indicator_iff (measurableSet_box (a + b))).mpr hφ)
  have hint : IntegrableOn (fun z : (Fin a → ℝ) × (Fin b → ℝ) ↦ φ (e z)) (box a ×ˢ box b) := by
    rw [← integrable_indicator_iff ((measurableSet_box a).prod (measurableSet_box b))]
    refine hint_comp.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ box a ×ˢ box b
    · have hz' : e z ∈ box (a + b) := by rwa [← Set.mem_preimage, hpre]
      simp [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · have hz' : e z ∉ box (a + b) := by rwa [← Set.mem_preimage, hpre]
      simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  rw [Measure.volume_eq_prod] at hint
  rw [boxIntegral_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding φ (box (a + b)), hpre,
    Measure.volume_eq_prod, setIntegral_prod (fun z ↦ φ (e z)) hint]
  refine setIntegral_congr_fun (measurableSet_box a) fun x _ ↦ ?_
  rw [boxIntegral_def]
  exact setIntegral_congr_fun (measurableSet_box b) fun y _ ↦ by rw [finAppendEquiv_apply]

/-- Fubini theorem for `boxIntegral` on functions continuous on $[0, 1]^{a+b}$. -/
theorem boxIntegral_add_of_continuousOn {a b : ℕ} {φ : (Fin (a + b) → ℝ) → ℝ}
    (hφ : ContinuousOn φ (box (a + b))) :
    boxIntegral (a + b) φ = boxIntegral a (fun x ↦ boxIntegral b (fun y ↦ φ (Fin.append x y))) :=
  boxIntegral_add (hφ.integrableOn_compact (isCompact_box (a + b)))

/-- Reindexing a cube integral along an equality of dimensions. -/
theorem boxIntegral_cast {M N : ℕ} (h : M = N) (φ : (Fin M → ℝ) → ℝ) :
    boxIntegral M φ = boxIntegral N (fun x ↦ φ (fun i ↦ x (Fin.cast h i))) := by subst h; rfl

private lemma integrableOn_box_of_continuous {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hφ : Continuous φ) : IntegrableOn φ (box N) :=
  hφ.continuousOn.integrableOn_compact (isCompact_box N)

/-- Integrating a continuous function depending only on the first `a` coordinates over
$[0, 1]^{a+b}$ reduces to its $[0, 1]^a$ cube integral. -/
theorem boxIntegral_castAdd {a b : ℕ} {φ : (Fin a → ℝ) → ℝ}
    (hφ : ContinuousOn φ (box a)) :
    boxIntegral (a + b) (fun z ↦ φ (fun i ↦ z (Fin.castAdd b i))) = boxIntegral a φ := by
  have hcont : ContinuousOn (fun z : Fin (a + b) → ℝ ↦ φ (fun i ↦ z (Fin.castAdd b i)))
      (box (a + b)) :=
    hφ.comp (continuous_pi fun i ↦ continuous_apply _).continuousOn fun z hz i _ ↦
      mem_box_iff.mp hz (Fin.castAdd b i)
  rw [boxIntegral_add_of_continuousOn hcont]
  refine boxIntegral_congr_box fun x _ ↦ ?_
  rw [show (fun y : Fin b → ℝ ↦ φ (fun i ↦ Fin.append x y (Fin.castAdd b i))) = fun _ ↦ φ x by
      ext y; congr 1; ext i; simp [Fin.append_left],
    boxIntegral_const]

/-- Cube integral of a coordinatewise monomial $\prod_i x_i^{e_i}$. -/
theorem boxIntegral_prod_pow {N : ℕ} (e : Fin N → ℕ) :
    boxIntegral N (fun x ↦ ∏ i : Fin N, x i ^ e i) = ∏ i : Fin N, 1 / ((e i : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [boxIntegral_add_of_continuousOn (Continuous.continuousOn (by fun_prop))]
    have hstep : ∀ x : Fin N → ℝ,
        boxIntegral 1 (fun y ↦ ∏ i : Fin (N + 1), Fin.append x y i ^ e i) =
          (∏ i : Fin N, x i ^ e (Fin.castAdd 1 i)) * (1 / ((e (Fin.natAdd N 0) : ℝ) + 1)) := by
      intro x
      have hsplit : (fun y : Fin 1 → ℝ ↦ ∏ i : Fin (N + 1), Fin.append x y i ^ e i) =
          fun y ↦ (∏ i : Fin N, x i ^ e (Fin.castAdd 1 i)) * (y 0 ^ e (Fin.natAdd N 0)) := by
        ext y; rw [Fin.prod_univ_add]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]) (by simp [Fin.append_right])
      rw [hsplit, boxIntegral_const_mul, boxIntegral_one, integral_pow]; simp [one_div]
    simp_rw [hstep, boxIntegral_mul_const, ih (fun i ↦ e (Fin.castAdd 1 i))]
    rw [Fin.prod_univ_castSucc]; rfl

/-- Cube integral of $(x_0 \cdots x_{\min(N, m) - 1})^e$ over $[0, 1]^N$. -/
theorem boxIntegral_subProd_pow (N m e : ℕ) :
    boxIntegral N (fun x ↦ (subProd x m) ^ e) = 1 / ((e : ℝ) + 1) ^ min N m := by
  have hfun : (fun x : Fin N → ℝ ↦ (subProd x m) ^ e) =
      fun x ↦ ∏ i : Fin N, x i ^ (if i.1 < m then e else 0) := by
    ext x; rw [subProd_def, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hfun, boxIntegral_prod_pow]
  have hprod : (∏ i : Fin N, 1 / (((if i.1 < m then e else 0 : ℕ) : ℝ) + 1)) =
      ∏ i : Fin N, if i.1 < m then 1 / ((e : ℝ) + 1) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by by_cases h : i.1 < m <;> simp [h]
  rw [hprod, ← Finset.prod_filter, Finset.prod_const]
  have hfilter : (Finset.univ.filter fun i : Fin N ↦ i.1 < m) =
      (Finset.range (min N m)).attach.map
        ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp i.2) (min_le_left _ _)⟩,
          fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun hi ↦ ⟨i.1, lt_min i.isLt hi, rfl⟩, fun ⟨a, ha, h⟩ ↦ h ▸ (lt_min_iff.mp ha).2⟩
  rw [hfilter, Finset.card_map, Finset.card_attach, Finset.card_range, one_div, inv_pow]
  simp [one_div]

end CubeIntegrals

section RationalDeformationMZV

/-- The truncated geometric tail sum $t_n(x) = x + x^2 + \cdots + x^n$. -/
def geomTailSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, x ^ j

/-- Definitional characterization of `geomTailSum`. -/
theorem geomTailSum_def (n : ℕ) (x : ℝ) :
    geomTailSum n x = ∑ j ∈ Finset.Icc 1 n, x ^ j := rfl

@[simp, grind =]
lemma geomTailSum_zero (x : ℝ) : geomTailSum 0 x = 0 := by simp [geomTailSum_def]

@[simp, grind =]
lemma geomTailSum_succ (n : ℕ) (x : ℝ) :
    geomTailSum (n + 1) x = geomTailSum n x + x ^ (n + 1) := by
  rw [geomTailSum_def, geomTailSum_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Identity $1 + t_n(x) = \sum_{j=0}^n x^j$. -/
lemma one_add_geomTailSum_eq (n : ℕ) (x : ℝ) :
    1 + geomTailSum n x = ∑ j ∈ Finset.range (n + 1), x ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomTailSum_succ, ← add_assoc, ih, Finset.sum_range_succ (fun j ↦ x ^ j) (n + 1)]

/-- Nonnegativity of $t_n(x)$ for $x \ge 0$. -/
lemma geomTailSum_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ geomTailSum n x :=
  Finset.sum_nonneg fun j _ ↦ pow_nonneg hx j

/-- Monotonicity of $t_n(x)$ in $n$ for $x \ge 0$. -/
lemma geomTailSum_mono_left {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    geomTailSum m x ≤ geomTailSum n x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun j _ _ ↦
    pow_nonneg hx j

/-- Monotonicity of $t_n(x)$ in $x \ge 0$. -/
lemma geomTailSum_mono_right {n : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    geomTailSum n x ≤ geomTailSum n y :=
  Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hx hxy j

/-- Linear upper bound $t_n(x) \le n x$ for $x \in [0, 1]$. -/
lemma geomTailSum_le_mul_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    geomTailSum n x ≤ (n : ℝ) * x := by
  calc geomTailSum n x ≤ ∑ _j ∈ Finset.Icc 1 n, x := Finset.sum_le_sum fun j hj ↦ by
        simpa using pow_le_pow_of_le_one hx.1 hx.2 (Finset.mem_Icc.mp hj).1
    _ = (n : ℝ) * x := by simp [Nat.card_Icc]

/-- Strict positivity $t_n(x) > 0$ for $n \ge 1$ and $x > 0$. -/
lemma geomTailSum_pos_of_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    0 < geomTailSum n x :=
  Finset.sum_pos' (fun j _ ↦ pow_nonneg hx.le j)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa using hx⟩

/-- Continuity of the polynomial $t_n$. -/
@[continuity, fun_prop]
lemma continuous_geomTailSum (n : ℕ) : Continuous (geomTailSum n) := by
  have h : geomTailSum n = fun x ↦ ∑ j ∈ Finset.Icc 1 n, x ^ j := rfl
  rw [h]; fun_prop

/-- The integrand $\prod_{m=0}^{r-1} \bigl(1 + t_n(x_1 \cdots x_{k_1+\cdots+k_{m+1}})\bigr)$
defining the rational deformation $T_n(k)$. -/
def rationalDeformIntegrand (n : ℕ) (k : List ℕ) (x : Fin k.sum → ℝ) : ℝ :=
  ∏ m : Fin k.length, (1 + geomTailSum n (subProd x (prefixSum k (m.1 + 1))))

/-- Definitional characterization of `rationalDeformIntegrand`. -/
theorem rationalDeformIntegrand_def (n : ℕ) (k : List ℕ) (x : Fin k.sum → ℝ) :
    rationalDeformIntegrand n k x =
      ∏ m : Fin k.length, (1 + geomTailSum n (subProd x (prefixSum k (m.1 + 1)))) := rfl

/-- Continuity of `rationalDeformIntegrand n k`. -/
@[continuity, fun_prop]
lemma continuous_rationalDeformIntegrand (n : ℕ) (k : List ℕ) :
    Continuous (rationalDeformIntegrand n k) := by
  have h : rationalDeformIntegrand n k =
      fun x ↦ ∏ m : Fin k.length, (1 + geomTailSum n (subProd x (prefixSum k (m.1 + 1)))) :=
    funext (rationalDeformIntegrand_def n k)
  rw [h]; fun_prop

/-- Lower bound $1 \le \mathrm{rationalDeformIntegrand}\,n\,k\,x$ on the unit cube. -/
lemma one_le_rationalDeformIntegrand_of_mem_box {n : ℕ} {k : List ℕ}
    {x : Fin k.sum → ℝ} (hx : x ∈ box k.sum) : 1 ≤ rationalDeformIntegrand n k x := by
  rw [rationalDeformIntegrand_def]
  exact Finset.one_le_prod₀ fun m _ ↦ by
    linarith [geomTailSum_nonneg (n := n) (subProd_nonneg_of_mem_box hx (prefixSum k (m.1 + 1)))]

/-- Nonnegativity of `rationalDeformIntegrand n k x` on the unit cube. -/
lemma rationalDeformIntegrand_nonneg_of_mem_box {n : ℕ} {k : List ℕ}
    {x : Fin k.sum → ℝ} (hx : x ∈ box k.sum) : 0 ≤ rationalDeformIntegrand n k x :=
  zero_le_one.trans (one_le_rationalDeformIntegrand_of_mem_box hx)

/-- Monotonicity of `rationalDeformIntegrand n k x` in $n$ on the unit cube. -/
lemma rationalDeformIntegrand_mono_left {m n : ℕ} (hmn : m ≤ n) {k : List ℕ}
    {x : Fin k.sum → ℝ} (hx : x ∈ box k.sum) :
    rationalDeformIntegrand m k x ≤ rationalDeformIntegrand n k x := by
  rw [rationalDeformIntegrand_def, rationalDeformIntegrand_def]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by
      linarith [geomTailSum_nonneg (n := m) (subProd_nonneg_of_mem_box hx (prefixSum k (j.1 + 1)))])
    fun j _ ↦ by gcongr; exact geomTailSum_mono_left hmn (subProd_nonneg_of_mem_box hx _)

/-- The rational deformation $T_n(k_1, \dots, k_r)$ of the multiple zeta-star value. -/
noncomputable def rationalDeform (n : ℕ) (k : List ℕ) : ℝ :=
  boxIntegral k.sum (rationalDeformIntegrand n k)

/-- Definitional characterization of `rationalDeform`. -/
theorem rationalDeform_def (n : ℕ) (k : List ℕ) :
    rationalDeform n k = boxIntegral k.sum (rationalDeformIntegrand n k) := rfl

@[simp, grind =]
theorem rationalDeform_nil (n : ℕ) : rationalDeform n [] = 1 := by
  have h : rationalDeformIntegrand n [] = fun _ ↦ 1 := by ext x; simp [rationalDeformIntegrand_def]
  rw [rationalDeform_def, h, boxIntegral_const]

@[simp, grind =]
theorem rationalDeform_zero (k : List ℕ) : rationalDeform 0 k = 1 := by
  have h : rationalDeformIntegrand 0 k = fun _ ↦ 1 := by ext x; simp [rationalDeformIntegrand_def]
  rw [rationalDeform_def, h, boxIntegral_const]

/-- Every rational deformation satisfies $1 \le T_n(k)$. -/
theorem one_le_rationalDeform (n : ℕ) (k : List ℕ) : 1 ≤ rationalDeform n k := by
  rw [rationalDeform_def, ← boxIntegral_const k.sum 1]
  exact boxIntegral_mono_on (integrableOn_box_of_continuous continuous_const)
    (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n k))
    fun x hx ↦ one_le_rationalDeformIntegrand_of_mem_box hx

/-- Monotonicity of $T_n(k)$ in the truncation parameter $n$. -/
theorem rationalDeform_mono_left {m n : ℕ} (hmn : m ≤ n) (k : List ℕ) :
    rationalDeform m k ≤ rationalDeform n k := by
  rw [rationalDeform_def, rationalDeform_def]
  exact boxIntegral_mono_on
    (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand m k))
    (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n k))
    fun x hx ↦ rationalDeformIntegrand_mono_left hmn hx

private lemma fin_Ici_succ_eq {r : ℕ} (s : Fin r) (h : s.1 + 1 < r) :
    Finset.Ici s = insert s (Finset.Ici ⟨s.1 + 1, h⟩) := by
  ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]; omega

private lemma fin_Ici_last_eq {r : ℕ} (s : Fin r) (h : ¬ s.1 + 1 < r) :
    Finset.Ici s = {s} := by
  ext j; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega

/-- Bijection between `Fin r → ℕ` and antitone `Fin r → ℕ` tuples via suffix partial sums. -/
def suffixSumEquiv (r : ℕ) : (Fin r → ℕ) ≃ {m : Fin r → ℕ // Antitone m} where
  toFun e :=
    ⟨fun s ↦ ∑ m ∈ Finset.Ici s, e m,
      fun _ _ hst ↦ Finset.sum_le_sum_of_subset (Finset.Ici_subset_Ici.mpr hst)⟩
  invFun m s := if h : s.1 + 1 < r then m.1 s - m.1 ⟨s.1 + 1, h⟩ else m.1 s
  left_inv e := by
    ext s; dsimp only
    split_ifs with h
    · rw [fin_Ici_succ_eq s h, Finset.sum_insert (by simp [Fin.le_def])]
      exact Nat.add_sub_cancel _ _
    · rw [fin_Ici_last_eq s h, Finset.sum_singleton]
  right_inv m := by
    ext s; dsimp only
    have haux : ∀ d (s : Fin r), r - s.1 ≤ d →
        (∑ j ∈ Finset.Ici s,
          if h : j.1 + 1 < r then m.1 j - m.1 ⟨j.1 + 1, h⟩ else m.1 j) = m.1 s := by
      intro d
      induction d with
      | zero =>
        intro s hs
        have hs' : ¬ s.1 + 1 < r := by omega
        simp [fin_Ici_last_eq s hs', hs']
      | succ d ih =>
        intro s hs
        by_cases h : s.1 + 1 < r
        · rw [fin_Ici_succ_eq s h, Finset.sum_insert (by simp [Fin.le_def])]
          simp only [h, ↓reduceDIte, ih ⟨s.1 + 1, h⟩ (by dsimp; omega)]
          exact Nat.sub_add_cancel (m.2 (by simp [Fin.le_def]))
        · simp [fin_Ici_last_eq s h, h]
    exact haux r s (Nat.sub_le _ _)

@[simp, grind =]
theorem suffixSumEquiv_apply {r : ℕ} (e : Fin r → ℕ) (s : Fin r) :
    (suffixSumEquiv r e).1 s = ∑ m ∈ Finset.Ici s, e m := rfl

private lemma prod_fin_sum_blocks {M : Type*} [CommMonoid M] (k : List ℕ)
    (f : ℕ → M) (c : Fin k.length → ℕ) :
    (∏ i : Fin k.sum, f (∑ m : Fin k.length, if i.1 < prefixSum k (m.1 + 1) then c m else 0)) =
      ∏ s : Fin k.length, f (∑ m ∈ Finset.Ici s, c m) ^ k[s.1] := by
  induction k with
  | nil =>
    rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 (i.cast List.sum_nil)),
      Finset.prod_eq_one (fun s _ ↦ Fin.elim0 (s.cast List.length_nil))]
  | cons a ks ih =>
    have hsum : (a :: ks).sum = a + ks.sum := List.sum_cons
    have hlen : (a :: ks).length = ks.length + 1 := List.length_cons
    rw [← (finCongr hsum).symm.prod_comp, ← (finCongr hlen).symm.prod_comp,
      Fin.prod_univ_add, Fin.prod_univ_succ]
    congr 1
    · have hconst : ∀ i : Fin a,
          (∑ m : Fin (a :: ks).length,
            if ((finCongr hsum).symm (Fin.castAdd ks.sum i)).1 <
                prefixSum (a :: ks) (m.1 + 1) then c m else 0) =
            ∑ m ∈ Finset.Ici (0 : Fin (ks.length + 1)), c ((finCongr hlen).symm m) := by
        intro i
        rw [show Finset.Ici (0 : Fin (ks.length + 1)) = Finset.univ by ext m; simp,
          ← (finCongr hlen).symm.sum_comp]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hlt : ((finCongr hsum).symm (Fin.castAdd ks.sum i)).1 <
            prefixSum (a :: ks) (m.1 + 1) := by
          simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_castAdd]
          cases m.1 with
          | zero => simp [prefixSum_cons_succ]
          | succ m' => simp [prefixSum_cons_succ]; omega
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
    · let c' : Fin ks.length → ℕ := fun m' ↦ c ((finCongr hlen).symm m'.succ)
      have hshift : ∀ j : Fin ks.sum,
          (∑ m : Fin (a :: ks).length,
            if ((finCongr hsum).symm (Fin.natAdd a j)).1 <
                prefixSum (a :: ks) (m.1 + 1) then c m else 0) =
            ∑ m' : Fin ks.length, if j.1 < prefixSum ks (m'.1 + 1) then c' m' else 0 := by
        intro j
        rw [← (finCongr hlen).symm.sum_comp, Fin.sum_univ_succ]
        have h0 : ¬ ((finCongr hsum).symm (Fin.natAdd a j)).1 <
            prefixSum (a :: ks) (((finCongr hlen).symm 0).1 + 1) := by
          simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_natAdd, Fin.val_zero,
            zero_add, prefixSum_cons_succ, prefixSum_zero]; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_add]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_natAdd, Fin.val_succ,
          prefixSum_cons_succ, Nat.add_lt_add_iff_left, c']
      simp_rw [hshift, ih c']
      refine Finset.prod_congr rfl fun s _ ↦ congrArg₂ (· ^ ·) (congrArg f ?_) (by simp)
      have hIci_sub : ∀ {N} (t : Fin N) (g : Fin N → ℕ),
          ∑ m ∈ Finset.Ici t, g m = ∑ m : Fin N, if t ≤ m then g m else 0 := fun t g ↦ by
        rw [← Finset.sum_filter]; congr 1; ext m; simp
      rw [hIci_sub s c', hIci_sub ((finCongr hlen).symm s.succ) c,
        ← (finCongr hlen).symm.sum_comp, Fin.sum_univ_succ]
      have hnot : ¬ (finCongr hlen).symm s.succ ≤ (finCongr hlen).symm 0 := by
        simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.le_def, Fin.val_cast, Fin.val_succ,
          Fin.val_zero]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_add]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hle_iff : (finCongr hlen).symm s.succ ≤ (finCongr hlen).symm m'.succ ↔ s ≤ m' := by
        simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.le_def, Fin.val_cast, Fin.val_succ]; omega
      rw [if_congr hle_iff rfl rfl]

/-- Rational expression for $T_n(k) \in \mathbb{Q}$. -/
def rationalDeformRat (n : ℕ) (k : List ℕ) : ℚ :=
  ∑ e ∈ Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1)),
    ∏ s : Fin k.length,
      1 / (((suffixSumEquiv k.length e).1 s + 1 : ℚ) ^ k[s.1])

/-- Definitional characterization of `rationalDeformRat`. -/
theorem rationalDeformRat_def (n : ℕ) (k : List ℕ) :
    rationalDeformRat n k =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1)),
        ∏ s : Fin k.length,
          1 / (((suffixSumEquiv k.length e).1 s + 1 : ℚ) ^ k[s.1]) := rfl

/-- Finite sum expansion of the rational deformation $T_n(k)$ over $\{0, \dots, n\}^r$. -/
theorem rationalDeform_eq_sum (n : ℕ) (k : List ℕ) :
    rationalDeform n k =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1)),
        ∏ s : Fin k.length,
          1 / (((suffixSumEquiv k.length e).1 s + 1 : ℝ) ^ k[s.1]) := by
  have hexpand : ∀ x : Fin k.sum → ℝ,
      rationalDeformIntegrand n k x =
        ∑ e ∈ Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1)),
          ∏ i : Fin k.sum,
            x i ^ (∑ m : Fin k.length, if i.1 < prefixSum k (m.1 + 1) then e m else 0) := fun x ↦ by
    rw [rationalDeformIntegrand_def]
    simp_rw [one_add_geomTailSum_eq]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    calc ∏ m : Fin k.length, subProd x (prefixSum k (m.1 + 1)) ^ e m
        = ∏ m : Fin k.length, ∏ i : Fin k.sum,
            (if i.1 < prefixSum k (m.1 + 1) then x i else 1) ^ e m :=
          Finset.prod_congr rfl fun m _ ↦ by rw [subProd_def, ← Finset.prod_pow]
      _ = ∏ i : Fin k.sum, ∏ m : Fin k.length,
            (if i.1 < prefixSum k (m.1 + 1) then x i else 1) ^ e m := Finset.prod_comm
      _ = ∏ i : Fin k.sum,
            x i ^ (∑ m : Fin k.length, if i.1 < prefixSum k (m.1 + 1) then e m else 0) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hpow : ∀ s : Finset (Fin k.length),
              (∏ m ∈ s, (if i.1 < prefixSum k (m.1 + 1) then x i else 1) ^ e m) =
                x i ^ (∑ m ∈ s, if i.1 < prefixSum k (m.1 + 1) then e m else 0) := by
            intro s; induction s using Finset.induction with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.prod_insert has, Finset.sum_insert has, ih, pow_add]; split_ifs <;> simp
          exact hpow Finset.univ
  rw [rationalDeform_def, funext hexpand, boxIntegral_def,
    integral_finsetSum _ fun e _ ↦ integrableOn_box_of_continuous (by fun_prop)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change boxIntegral k.sum (fun x ↦ ∏ i : Fin k.sum,
      x i ^ (∑ m : Fin k.length, if i.1 < prefixSum k (m.1 + 1) then e m else 0)) = _
  rw [boxIntegral_prod_pow, prod_fin_sum_blocks k (fun u ↦ (1 : ℝ) / ((u : ℝ) + 1)) e]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [suffixSumEquiv_apply, one_div, inv_pow, ← one_div]

/-- Rationality of $T_n(k)$: casting `rationalDeformRat n k : ℚ` to `ℝ` equals
`rationalDeform n k`. -/
@[simp, norm_cast]
theorem coe_rationalDeformRat (n : ℕ) (k : List ℕ) :
    (rationalDeformRat n k : ℝ) = rationalDeform n k := by
  rw [rationalDeformRat_def, rationalDeform_eq_sum]; push_cast; rfl

/-- Summability of the multiple zeta-star series for $(2, 1, \dots, 1)$. -/
theorem summable_multipleZetaStar_two_replicate (r : ℕ) :
    Summable (fun m : {n : Fin (2 :: List.replicate r 1).length → ℕ // Antitone n} ↦
      ∏ i : Fin (2 :: List.replicate r 1).length,
        1 / ((m.1 i + 1 : ℝ) ^ (2 :: List.replicate r 1)[i])) := by
  let f : {n : Fin (r + 1) → ℕ // Antitone n} → ℝ := fun m ↦
    (1 / ((m.1 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin r, (1 / (m.1 i.succ + 1 : ℝ))
  let eCast : {n : Fin (2 :: List.replicate r 1).length → ℕ // Antitone n} ≃
      {n : Fin (r + 1) → ℕ // Antitone n} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (by simp) i), fun i j hij ↦ m.2 hij⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (by simp) i), fun i j hij ↦ m.2 hij⟩
      left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by congr 1)
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ by congr 1) }
  have heq : (fun m : {n : Fin (2 :: List.replicate r 1).length → ℕ // Antitone n} ↦
      ∏ i : Fin (2 :: List.replicate r 1).length,
        1 / ((m.1 i + 1 : ℝ) ^ (2 :: List.replicate r 1)[i])) = f ∘ eCast := by
    ext m; dsimp only [Function.comp_apply, f]
    let eFin : Fin (2 :: List.replicate r 1).length ≃ Fin (r + 1) := finCongr (by simp)
    have hcongr : (∏ i : Fin (2 :: List.replicate r 1).length,
        1 / ((m.1 i + 1 : ℝ) ^ (2 :: List.replicate r 1)[i])) =
        ∏ i : Fin (2 :: List.replicate r 1).length,
          1 / ((m.1 (eFin.symm (eFin i)) + 1 : ℝ) ^
            (2 :: List.replicate r 1)[eFin.symm (eFin i)]) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [eFin]
    rw [hcongr, eFin.prod_comp (fun j : Fin (r + 1) ↦
        1 / ((m.1 (eFin.symm j) + 1 : ℝ) ^ (2 :: List.replicate r 1)[eFin.symm j])),
      Fin.prod_univ_succ]
    simp [eFin, eCast]
  rw [heq, eCast.summable_iff, ← (_root_.MultipleZeta.antitoneSuccEquiv r).symm.summable_iff]
  refine (summable_sigma_of_nonneg (fun z ↦ by
      dsimp only [Function.comp_apply, f]; positivity)).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  rw [show (fun x : ℕ ↦ ∑' y : _root_.MultipleZeta.BoundedAntitone r x,
      (f ∘ (_root_.MultipleZeta.antitoneSuccEquiv r).symm) ⟨x, y⟩) =
      fun n : ℕ ↦ _root_.MultipleZeta.boundedAntitoneSum n r / ((n + 1 : ℝ) ^ 1) by
    ext n; rw [tsum_fintype, pow_one, _root_.MultipleZeta.boundedAntitoneSum_def]
    simp only [Function.comp_apply, f, _root_.MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
      _root_.MultipleZeta.antitoneSuccEquiv_symm_apply_succ]
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [sq, ← div_div, div_mul_eq_mul_div]]
  exact _root_.MultipleZeta.summable_boundedAntitoneSum_div_pow le_rfl r

/-- Summability of the multiple zeta-star series for any admissible index $(a :: ks)$ with
$a \ge 2$ and all entries in $ks$ at least $1$. -/
theorem summable_multipleZetaStar_of_head_ge_two {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) :
    Summable (fun m : {n : Fin (a :: ks).length → ℕ // Antitone n} ↦
      ∏ i : Fin (a :: ks).length, 1 / ((m.1 i + 1 : ℝ) ^ (a :: ks)[i])) := by
  let r := ks.length
  let eCast : {n : Fin (a :: ks).length → ℕ // Antitone n} ≃
      {n : Fin (2 :: List.replicate r 1).length → ℕ // Antitone n} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (by simp [r]) i), fun i j hij ↦ m.2 hij⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (by simp [r]) i), fun i j hij ↦ m.2 hij⟩
      left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by congr 1)
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ by congr 1) }
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((summable_multipleZetaStar_two_replicate r).comp_injective eCast.injective)
  dsimp only [Function.comp_apply]
  let eFin : Fin (a :: ks).length ≃ Fin (2 :: List.replicate r 1).length := finCongr (by simp [r])
  have hcongr : (∏ i : Fin (a :: ks).length,
      1 / ((m.1 i + 1 : ℝ) ^ (a :: ks)[i])) =
      ∏ i : Fin (a :: ks).length,
        1 / ((m.1 (eFin.symm (eFin i)) + 1 : ℝ) ^ (a :: ks)[(eFin.symm (eFin i)).1]) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [eFin]
  rw [hcongr, eFin.prod_comp (fun j ↦
      1 / ((m.1 (eFin.symm j) + 1 : ℝ) ^ (a :: ks)[(eFin.symm j).1]))]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  have hbase : (1 : ℝ) ≤ (eCast m).1 j + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) ((eCast m).1 j)]
  have hexp : (2 :: List.replicate r 1)[j.1] ≤ (a :: ks)[(eFin.symm j).1] := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simpa [eFin] using ha
    · have hj' : j'.1 < ks.length := by
        have := j'.isLt; simp only [List.length_replicate] at this; exact this
      simp only [Fin.val_succ, List.getElem_cons_succ, List.getElem_replicate, eFin,
        finCongr_symm, finCongr_apply, Fin.val_cast]
      exact hks ks[j'.1] (List.getElem_mem hj')
  simp only [eCast, Equiv.coe_fn_mk, eFin, finCongr_symm, finCongr_apply, Fin.val_cast]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hexp)

/-- Upper bound $T_n(a :: ks) \le \zeta^\star(a :: ks)$ for $a \ge 2$ and $c \ge 1$ in $ks$. -/
theorem rationalDeform_le_multipleZetaStar {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) (n : ℕ) :
    rationalDeform n (a :: ks) ≤ multipleZetaStar (a :: ks) := by
  let k := a :: ks
  let f : {n : Fin k.length → ℕ // Antitone n} → ℝ := fun m ↦
    ∏ s : Fin k.length, 1 / ((m.1 s + 1 : ℝ) ^ k[s])
  rw [_root_.MultipleZeta.multipleZetaStar_def k, rationalDeform_eq_sum]
  let S := (Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1))).image
    (suffixSumEquiv k.length)
  have hS : (∑ e ∈ Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1)),
      ∏ s : Fin k.length, 1 / (((suffixSumEquiv k.length e).1 s + 1 : ℝ) ^ k[s.1])) =
      ∑ m ∈ S, f m := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ (suffixSumEquiv k.length).injective hxy)]; rfl
  rw [hS]
  exact (summable_multipleZetaStar_of_head_ge_two ha hks).sum_le_tsum S
    fun m _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Convergence $T_n(a :: ks) \to \zeta^\star(a :: ks)$ as $n \to \infty$ for $a \ge 2$ and
all entries of $ks$ at least $1$. -/
theorem tendsto_rationalDeform_eq_multipleZetaStar {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) :
    Filter.Tendsto (fun n ↦ rationalDeform n (a :: ks)) Filter.atTop
      (𝓝 (multipleZetaStar (a :: ks))) := by
  let k := a :: ks
  let f : {n : Fin k.length → ℕ // Antitone n} → ℝ := fun m ↦
    ∏ s : Fin k.length, 1 / ((m.1 s + 1 : ℝ) ^ k[s])
  have hsum : Summable f := summable_multipleZetaStar_of_head_ge_two ha hks
  rw [_root_.MultipleZeta.multipleZetaStar_def k, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum.hasSum ε hε
  refine ⟨F.sup (fun m ↦ m.1 ⟨0, Nat.succ_pos _⟩), fun n hn ↦ ?_⟩
  let S := (Fintype.piFinset (fun _ : Fin k.length ↦ Finset.range (n + 1))).image
    (suffixSumEquiv k.length)
  have hsub : F ⊆ S := fun m hm ↦ Finset.mem_image.mpr
    ⟨(suffixSumEquiv k.length).symm m, Fintype.mem_piFinset.mpr fun s ↦ by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        have hle1 : ((suffixSumEquiv k.length).symm m) s ≤ m.1 s := by
          change (if h : s.1 + 1 < k.length then m.1 s - m.1 ⟨s.1 + 1, h⟩ else m.1 s) ≤ m.1 s
          split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]
        have hle2 : m.1 s ≤ m.1 ⟨0, Nat.succ_pos _⟩ := m.2 (Fin.zero_le s)
        have hle3 : m.1 ⟨0, Nat.succ_pos _⟩ ≤ F.sup (fun m ↦ m.1 ⟨0, Nat.succ_pos _⟩) :=
          Finset.le_sup (f := fun m ↦ m.1 ⟨0, Nat.succ_pos _⟩) hm
        omega,
      (suffixSumEquiv k.length).apply_symm_apply m⟩
  have hS : rationalDeform n k = ∑ m ∈ S, f m := by
    rw [rationalDeform_eq_sum,
      Finset.sum_image (fun x _ y _ hxy ↦ (suffixSumEquiv k.length).injective hxy)]; rfl
  rw [hS]
  exact hF S hsub

/-- Multiple cube integral representation of $\zeta^\star(a :: ks)$ for $a \ge 2$ and all
entries of $ks$ at least $1$. -/
theorem multipleZetaStar_eq_integral {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) :
    multipleZetaStar (a :: ks) =
      boxIntegral (a :: ks).sum (fun x ↦
        ∏ m : Fin (a :: ks).length,
          1 / (1 - subProd x (prefixSum (a :: ks) (m.1 + 1)))) := by
  let k := a :: ks
  let openBox : Set (Fin k.sum → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  let F : (Fin k.sum → ℝ) → ℝ := fun x ↦
    ∏ m : Fin k.length, 1 / (1 - subProd x (prefixSum k (m.1 + 1)))
  have hpos_sum : 0 < k.sum := Nat.lt_of_lt_of_le (by omega) (by simp [k] : a ≤ k.sum)
  have hae : openBox =ᵐ[volume] box k.sum := by
    dsimp only [openBox]; rw [box_def, Set.pi_univ_Icc]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hopen_sub : openBox ⊆ box k.sum := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
  have hae_mem : ∀ᵐ x ∂(volume.restrict (box k.sum)), x ∈ openBox := by
    rw [← Measure.restrict_congr_set hae]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hsub_lt : ∀ x ∈ openBox, ∀ m : Fin k.length, subProd x (prefixSum k (m.1 + 1)) < 1 := by
    intro x hx m
    have hpre1 : 1 ≤ prefixSum k (m.1 + 1) := by
      have : a ≤ prefixSum k (m.1 + 1) := by
        simp only [k, prefixSum_cons_succ]; exact Nat.le_add_right _ _
      omega
    have h1 : subProd x 1 = x ⟨0, hpos_sum⟩ := by
      rw [subProd_def, Finset.prod_eq_single ⟨0, hpos_sum⟩]
      · simp
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [show ¬ i.1 < 1 by omega]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc subProd x (prefixSum k (m.1 + 1))
        ≤ subProd x 1 := subProd_antitone_in_idx (hopen_sub hx) hpre1
      _ = x ⟨0, hpos_sum⟩ := h1
      _ < 1 := (hx ⟨0, hpos_sum⟩ (Set.mem_univ _)).2
  have hpt_tendsto : ∀ x ∈ openBox,
      Filter.Tendsto (fun n ↦ rationalDeformIntegrand n k x) Filter.atTop (𝓝 (F x)) := by
    intro x hx
    simp only [rationalDeformIntegrand, F]
    refine tendsto_finsetProd Finset.univ fun m _ ↦ ?_
    have hu0 : 0 ≤ subProd x (prefixSum k (m.1 + 1)) :=
      subProd_nonneg_of_mem_box (hopen_sub hx) _
    have hu1 : subProd x (prefixSum k (m.1 + 1)) < 1 := hsub_lt x hx m
    simp_rw [one_add_geomTailSum_eq]
    rw [one_div, ← tsum_geometric_of_lt_one hu0 hu1]
    exact ((summable_geometric_of_lt_one hu0 hu1).hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
  have h_mono : ∀ᵐ x ∂(volume.restrict (box k.sum)),
      Monotone (fun n ↦ rationalDeformIntegrand n k x) :=
    hae_mem.mono fun x hx _ _ hmn ↦ rationalDeformIntegrand_mono_left hmn (hopen_sub hx)
  have h_tendsto : ∀ᵐ x ∂(volume.restrict (box k.sum)),
      Filter.Tendsto (fun n ↦ rationalDeformIntegrand n k x) Filter.atTop (𝓝 (F x)) :=
    hae_mem.mono fun x hx ↦ hpt_tendsto x hx
  have hF_nonneg : 0 ≤ᵐ[volume.restrict (box k.sum)] F :=
    hae_mem.mono fun x hx ↦ Finset.prod_nonneg fun m _ ↦
      one_div_nonneg.mpr (sub_nonneg.mpr (hsub_lt x hx m).le)
  have hl_tendsto : Filter.Tendsto
      (fun n ↦ ∫⁻ x in box k.sum, ENNReal.ofReal (rationalDeformIntegrand n k x))
      Filter.atTop (𝓝 (∫⁻ x in box k.sum, ENNReal.ofReal (F x))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (continuous_rationalDeformIntegrand n k).aemeasurable.ennreal_ofReal)
      (h_mono.mono fun _ hx _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hx hmn))
      (h_tendsto.mono fun _ hx ↦ (ENNReal.continuous_ofReal.tendsto _).comp hx)
  have hl_le : ∫⁻ x in box k.sum, ENNReal.ofReal (F x) ≤ ENNReal.ofReal (multipleZetaStar k) := by
    refine le_of_tendsto hl_tendsto (Eventually.of_forall fun n ↦ ?_)
    have hl_eq : ∫⁻ x in box k.sum, ENNReal.ofReal (rationalDeformIntegrand n k x) =
        ENNReal.ofReal (rationalDeform n k) := by
      rw [rationalDeform_def, boxIntegral_def]
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n k))
        ((ae_restrict_iff' (measurableSet_box _)).mpr
          (ae_of_all _ fun _ hx ↦ rationalDeformIntegrand_nonneg_of_mem_box hx))).symm
    rw [hl_eq]
    exact ENNReal.ofReal_le_ofReal (rationalDeform_le_multipleZetaStar ha hks n)
  have hF_int : IntegrableOn F (box k.sum) :=
    ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n ↦ (continuous_rationalDeformIntegrand n k).aestronglyMeasurable) h_tendsto,
      (hasFiniteIntegral_iff_ofReal hF_nonneg).mpr (hl_le.trans_lt ENNReal.ofReal_lt_top)⟩
  exact tendsto_nhds_unique (tendsto_rationalDeform_eq_multipleZetaStar ha hks) (by
    simp_rw [rationalDeform_def, boxIntegral_def]
    exact integral_tendsto_of_tendsto_of_monotone
      (fun n ↦ integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n k))
      hF_int h_mono h_tendsto)

end RationalDeformationMZV

section LimitingBounds

private noncomputable def subsetProdSum (m N s : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
    ∏ k : Fin N, ((m + 1 : ℝ) / ((m + 1 : ℝ) + ((S.filter (fun j ↦ k ≤ j)).card : ℝ)))

private lemma subsetProdSum_zero (m N : ℕ) : subsetProdSum m N 0 = 1 := by
  have hm : (m + 1 : ℝ) ≠ 0 := by positivity
  simp [subsetProdSum, Finset.powersetCard_zero, hm]

private lemma card_filter_map_succ {N : ℕ} (S' : Finset (Fin N)) (i : Fin N) :
    ((S'.map (Fin.succEmb N)).filter (fun j ↦ i.succ ≤ j)).card =
      (S'.filter (fun j ↦ i ≤ j)).card := by
  rw [show (S'.map (Fin.succEmb N)).filter (fun j ↦ i.succ ≤ j) =
      (S'.filter (fun j ↦ i ≤ j)).map (Fin.succEmb N) by
    ext j; simp only [Finset.mem_filter, Finset.mem_map, Fin.succEmb]
    exact ⟨fun ⟨⟨a, ha, hja⟩, hle⟩ ↦ ⟨a, ⟨ha, by simpa [← hja] using hle⟩, hja⟩,
      fun ⟨a, ⟨ha, hle⟩, hja⟩ ↦ ⟨⟨a, ha, hja⟩, by simpa [← hja] using hle⟩⟩,
    Finset.card_map]

private lemma sum_powersetCard_map {α β : Type*}
    (f : α ↪ β) (s : Finset α) (k : ℕ) (g : Finset β → ℝ) :
    ∑ S ∈ (s.map f).powersetCard k, g S = ∑ S' ∈ s.powersetCard k, g (S'.map f) := by
  classical
  rw [Finset.powersetCard_map, Finset.sum_map]; rfl

private lemma subsetProdSum_succ_succ (m N s : ℕ) :
    subsetProdSum m (N + 1) (s + 1) =
      ((m + 1 : ℝ) / ((m + 1 : ℝ) + (s + 1 : ℝ))) *
        (subsetProdSum m N s + subsetProdSum m N (s + 1)) := by
  let U : Finset (Fin (N + 1)) := (Finset.univ : Finset (Fin N)).map (Fin.succEmb N)
  have h0U : (0 : Fin (N + 1)) ∉ U := by simp [U]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = insert 0 U := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [U]
  have hdisj : Disjoint (U.powersetCard (s + 1)) ((U.powersetCard s).image (insert 0)) := by
    rw [Finset.disjoint_left]
    rintro S hS1 hS2
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
    exact h0U ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self 0 T))
  let w : Finset (Fin (N + 1)) → ℝ := fun S ↦
    ∏ k : Fin (N + 1), ((m + 1 : ℝ) / ((m + 1 : ℝ) + ((S.filter (fun j ↦ k ≤ j)).card : ℝ)))
  have h0mem : ∀ S : Finset (Fin (N + 1)), S.filter (fun j ↦ (0 : Fin (N + 1)) ≤ j) = S :=
    fun S ↦ by ext j; simp
  have hsum1 : ∑ S ∈ U.powersetCard (s + 1), w S =
      ((m + 1 : ℝ) / ((m + 1 : ℝ) + (s + 1 : ℝ))) * subsetProdSum m N (s + 1) := by
    rw [sum_powersetCard_map, subsetProdSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    simp only [w, Fin.prod_univ_succ, h0mem, Finset.card_map,
      (Finset.mem_powersetCard.mp hS').2, Nat.cast_add, Nat.cast_one]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by rw [card_filter_map_succ])
  have hsum2 : ∑ S ∈ (U.powersetCard s).image (insert 0), w S =
      ((m + 1 : ℝ) / ((m + 1 : ℝ) + (s + 1 : ℝ))) * subsetProdSum m N s := by
    rw [Finset.sum_image fun A hA B hB hAB ↦ by
        have h0A : (0 : Fin (N + 1)) ∉ A := fun h ↦ h0U ((Finset.mem_powersetCard.mp hA).1 h)
        have h0B : (0 : Fin (N + 1)) ∉ B := fun h ↦ h0U ((Finset.mem_powersetCard.mp hB).1 h)
        simpa [Finset.erase_insert h0A, Finset.erase_insert h0B] using congrArg (·.erase 0) hAB,
      sum_powersetCard_map, subsetProdSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have h0S' : (0 : Fin (N + 1)) ∉ S'.map (Fin.succEmb N) := by simp
    simp only [w, Fin.prod_univ_succ, h0mem, Finset.card_insert_of_notMem h0S', Finset.card_map,
      (Finset.mem_powersetCard.mp hS').2, Nat.cast_add, Nat.cast_one]
    refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hnot : ¬ i.succ ≤ (0 : Fin (N + 1)) := Fin.not_le.mpr (Fin.succ_pos i)
    rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), card_filter_map_succ]
  change ∑ S ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (s + 1), w S = _
  rw [huniv, Finset.powersetCard_succ_insert h0U, Finset.sum_union hdisj, hsum1, hsum2]
  ring

private lemma subsetProdSum_le (m N s : ℕ) :
    subsetProdSum m N s ≤ (m + 1 : ℝ) ^ s / (s.factorial : ℝ) := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => simp [subsetProdSum_zero]
    | succ s =>
      rw [subsetProdSum, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
      positivity
  | succ N ih =>
    cases s with
    | zero => simp [subsetProdSum_zero]
    | succ s =>
      rw [subsetProdSum_succ_succ]
      have hc : 0 ≤ (m + 1 : ℝ) / ((m + 1 : ℝ) + (s + 1 : ℝ)) := by positivity
      calc _ ≤ ((m + 1 : ℝ) / ((m + 1 : ℝ) + (s + 1 : ℝ))) *
              ((m + 1 : ℝ) ^ s / (s.factorial : ℝ) +
                (m + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (ih s) (ih (s + 1))) hc
        _ = (m + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- For $r \ge 2$, $m \in \mathbb{N}$, and $u > 0$,
$\int_{[0, 1]^{r-1}} \prod_{i=1}^{r-1} (1 + u x_1 \cdots x_i) \cdot (x_1 \cdots x_{r-1})^m \, dx
< e^{(m+1)u} / (m+1)^{r-1}$. -/
theorem boxIntegral_subProd_prod_lt {r : ℕ} (hr : 2 ≤ r) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    boxIntegral (r - 1) (fun x ↦
      (∏ i : Fin (r - 1), (1 + u * subProd x (i.1 + 1))) * (subProd x (r - 1)) ^ m) <
      Real.exp ((m + 1 : ℝ) * u) / (m + 1 : ℝ) ^ (r - 1) := by
  let N := r - 1
  have hNr : N + 1 = r := by omega
  have hexpand : ∀ x : Fin N → ℝ,
      (∏ i : Fin N, (1 + u * subProd x (i.1 + 1))) * (subProd x N) ^ m =
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          u ^ S.card * ∏ k : Fin N, x k ^ (m + (S.filter (fun j ↦ k ≤ j)).card) := by
    intro x
    rw [Finset.prod_one_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hprod2 : (∏ i ∈ S, subProd x (i.1 + 1)) =
        ∏ k : Fin N, x k ^ (S.filter (fun j ↦ k ≤ j)).card := by
      have hsub : ∀ i : Fin N, subProd x (i.1 + 1) =
          ∏ k : Fin N, if k ≤ i then x k else 1 := fun i ↦ by
        rw [subProd_def]
        exact Finset.prod_congr rfl fun k _ ↦ by simp only [Fin.le_def, Nat.lt_succ_iff]
      simp_rw [hsub]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← Finset.prod_filter, Finset.prod_const]
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc, hprod2,
      subProd_eq_prod_of_le x le_rfl, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [← pow_add, add_comm])
  have hint_eq : boxIntegral N (fun x ↦
      (∏ i : Fin N, (1 + u * subProd x (i.1 + 1))) * (subProd x N) ^ m) =
      (∑ s ∈ Finset.range r, u ^ s * subsetProdSum m N s) / (m + 1 : ℝ) ^ N := by
    rw [show (fun x : Fin N → ℝ ↦
        (∏ i : Fin N, (1 + u * subProd x (i.1 + 1))) * (subProd x N) ^ m) =
        fun x ↦ ∑ S ∈ (Finset.univ : Finset (Fin N)).powerset,
          u ^ S.card * ∏ k : Fin N, x k ^ (m + (S.filter (fun j ↦ k ≤ j)).card) from
        funext hexpand,
      boxIntegral_def,
      integral_finsetSum _ fun S _ ↦ integrableOn_box_of_continuous (by fun_prop)]
    have hterm : ∀ S : Finset (Fin N),
        (∫ x in box N, u ^ S.card *
          ∏ k : Fin N, x k ^ (m + (S.filter (fun j ↦ k ≤ j)).card)) =
          (u ^ S.card * ∏ k : Fin N,
            ((m + 1 : ℝ) / ((m + 1 : ℝ) + ((S.filter (fun j ↦ k ≤ j)).card : ℝ)))) /
              (m + 1 : ℝ) ^ N := fun S ↦ by
      change boxIntegral N (fun x ↦ u ^ S.card *
        ∏ k : Fin N, x k ^ (m + (S.filter (fun j ↦ k ≤ j)).card)) = _
      rw [boxIntegral_const_mul, boxIntegral_prod_pow]
      have hdiv : ∀ k : Fin N,
          1 / (((m + (S.filter (fun j ↦ k ≤ j)).card : ℕ) : ℝ) + 1) =
            ((m + 1 : ℝ) / ((m + 1 : ℝ) + ((S.filter (fun j ↦ k ≤ j)).card : ℝ))) /
              (m + 1 : ℝ) := fun k ↦ by push_cast; field_simp; ring
      simp_rw [hdiv, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range r)
      (fun S _ ↦ Finset.mem_range.mpr (by
        have hle := Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.powersetCard_eq_filter, subsetProdSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  have hle : boxIntegral N (fun x ↦
      (∏ i : Fin N, (1 + u * subProd x (i.1 + 1))) * (subProd x N) ^ m) ≤
      (∑ s ∈ Finset.range r, ((m + 1 : ℝ) * u) ^ s / (s.factorial : ℝ)) /
        (m + 1 : ℝ) ^ N := by
    rw [hint_eq]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    calc u ^ s * subsetProdSum m N s
        ≤ u ^ s * ((m + 1 : ℝ) ^ s / (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (subsetProdSum_le m N s) (pow_nonneg hu.le s)
      _ = ((m + 1 : ℝ) * u) ^ s / (s.factorial : ℝ) := by
          rw [mul_div_assoc', mul_pow, mul_comm ((m + 1 : ℝ) ^ s) (u ^ s)]
  have hlt : ∑ s ∈ Finset.range r, ((m + 1 : ℝ) * u) ^ s / (s.factorial : ℝ) <
      Real.exp ((m + 1 : ℝ) * u) := by
    have hpos : 0 < (m + 1 : ℝ) * u := by positivity
    calc _ < ∑ s ∈ Finset.range (r + 1), ((m + 1 : ℝ) * u) ^ s / (s.factorial : ℝ) := by
          rw [Finset.sum_range_succ]; exact lt_add_of_pos_right _ (by positivity)
      _ ≤ Real.exp ((m + 1 : ℝ) * u) := Real.sum_le_exp_of_nonneg hpos.le (r + 1)
  exact hle.trans_lt (div_lt_div_of_pos_right hlt (by positivity))

private lemma rationalDeform_append_singleton_sub (n : ℕ) (k : List ℕ) (a : ℕ) :
    rationalDeform n (k ++ [a]) - rationalDeform n k =
      boxIntegral (k.sum + a) (fun z ↦
        rationalDeformIntegrand n k (fun i ↦ z (Fin.castAdd a i)) *
          geomTailSum n (subProd z (k.sum + a))) := by
  have hsum : (k ++ [a]).sum = k.sum + a := by simp
  have hlen : (k ++ [a]).length = k.length + 1 := by simp
  have hint_eq : ∀ z : Fin (k.sum + a) → ℝ,
      rationalDeformIntegrand n (k ++ [a]) (fun i ↦ z (Fin.cast hsum i)) =
        rationalDeformIntegrand n k (fun i ↦ z (Fin.castAdd a i)) +
          rationalDeformIntegrand n k (fun i ↦ z (Fin.castAdd a i)) *
            geomTailSum n (subProd z (k.sum + a)) := fun z ↦ by
    rw [rationalDeformIntegrand_def, ← (finCongr hlen).symm.prod_comp, Fin.prod_univ_castSucc]
    have hfirst : (∏ m : Fin k.length,
        (1 + geomTailSum n (subProd (fun i ↦ z (Fin.cast hsum i))
          (prefixSum (k ++ [a]) (((finCongr hlen).symm m.castSucc).1 + 1))))) =
        rationalDeformIntegrand n k (fun i ↦ z (Fin.castAdd a i)) := by
      rw [rationalDeformIntegrand_def]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hpre : prefixSum (k ++ [a]) (m.1 + 1) = prefixSum k (m.1 + 1) := by
        simp [prefixSum_def, List.take_append_of_le_length m.isLt]
      rw [show ((finCongr hlen).symm m.castSucc).1 + 1 = m.1 + 1 by simp,
        hpre, subProd_cast hsum, subProd_castAdd z (prefixSum_le_sum k (m.1 + 1))]
    rw [hfirst, show ((finCongr hlen).symm (Fin.last k.length)).1 + 1 = k.length + 1 by simp,
      show prefixSum (k ++ [a]) (k.length + 1) = k.sum + a by simp, subProd_cast hsum, mul_one_add]
  rw [rationalDeform_def, boxIntegral_cast hsum, funext hint_eq,
    boxIntegral_add_fun (integrableOn_box_of_continuous (by fun_prop))
      (integrableOn_box_of_continuous (by fun_prop)),
    boxIntegral_castAdd (continuous_rationalDeformIntegrand n k).continuousOn,
    ← rationalDeform_def, add_sub_cancel_left]

private lemma rationalDeform_le_append_singleton (n : ℕ) (k : List ℕ) (a : ℕ) :
    rationalDeform n k ≤ rationalDeform n (k ++ [a]) := by
  rw [← sub_nonneg, rationalDeform_append_singleton_sub]
  exact boxIntegral_nonneg_of_nonneg fun z hz ↦ mul_nonneg
    (rationalDeformIntegrand_nonneg_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _))
    (geomTailSum_nonneg (subProd_nonneg_of_mem_box hz _))

/-- Appending a positive entry $a \ge 1$ strictly increases $T_n(k)$ whenever $n \ge 1$. -/
theorem rationalDeform_lt_append_singleton {n : ℕ} (hn : 1 ≤ n) (k : List ℕ) {a : ℕ}
    (ha : 1 ≤ a) : rationalDeform n k < rationalDeform n (k ++ [a]) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [← sub_pos, rationalDeform_append_singleton_sub]
  refine boxIntegral_pos_of_continuousOn_nonneg_exists_pos
    (Continuous.continuousOn (by fun_prop)) (fun z hz ↦ mul_nonneg
      (rationalDeformIntegrand_nonneg_of_mem_box (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz _))
      (geomTailSum_nonneg (subProd_nonneg_of_mem_box hz _)))
    ⟨fun _ ↦ 1 / 2, mem_box_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : 1 ≤ rationalDeformIntegrand n k (fun _ ↦ (1 / 2 : ℝ)) :=
    one_le_rationalDeformIntegrand_of_mem_box
      (mem_box_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)
  have hsub : 0 < subProd (fun _ : Fin (k.sum + (a' + 1)) ↦ (1 / 2 : ℝ)) (k.sum + (a' + 1)) := by
    rw [subProd_eq_prod_of_le _ le_rfl]; exact Finset.prod_pos fun _ _ ↦ by norm_num
  exact mul_pos (zero_lt_one.trans_le h1) (geomTailSum_pos_of_pos hn hsub)

/-- For $n \ge 1$ and $k : \mathbb{N} \to \mathbb{N}$ with $k_i \ge 1$, the prefix rational
deformations $r \mapsto T_n(k_0, \dots, k_{r-1})$ are strictly increasing. -/
theorem rationalDeform_strictMono_prefix {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    StrictMono (fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i)) := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  rw [show (List.ofFn fun i : Fin (r + 1) ↦ k i) = (List.ofFn fun i : Fin r ↦ k i) ++ [k r] by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl]
  exact rationalDeform_lt_append_singleton hn _ (hk r)

private lemma prefixSum_lt_prefixSum_of_lt {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k.length) :
    prefixSum k i < prefixSum k j := by
  induction k generalizing i j with
  | nil => simp at hj; omega
  | cons a ks ih =>
    have ha : 1 ≤ a := hk a List.mem_cons_self
    have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem a hc)
    cases i with
    | zero => cases j with
      | zero => omega
      | succ j' => rw [prefixSum_zero, prefixSum_cons_succ]; omega
    | succ i' => cases j with
      | zero => omega
      | succ j' =>
        rw [prefixSum_cons_succ, prefixSum_cons_succ]
        have := ih hks (i := i') (j := j') (by omega) (Nat.le_of_succ_le_succ (by simpa using hj))
        omega

/-- Replacing every positive entry $k_i \ge 1$ of $k$ by $1$ (preserving $k.\mathrm{sum}$) does not
decrease $T_n(k)$. -/
theorem rationalDeform_le_replicate_one (n : ℕ) {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    rationalDeform n k ≤ rationalDeform n (List.replicate k.sum 1) := by
  have hrep : (List.replicate k.sum 1).sum = k.sum := by simp
  have hlen : (List.replicate k.sum 1).length = k.sum := by simp
  have hpre_pos : ∀ m : Fin k.length, 1 ≤ prefixSum k (m.1 + 1) := fun m ↦ by
    have h0 : 0 < prefixSum k (m.1 + 1) := by
      rw [← prefixSum_zero k]; exact prefixSum_lt_prefixSum_of_lt hk (Nat.succ_pos m.1) m.isLt
    omega
  let φ : Fin k.length → Fin k.sum := fun m ↦
    ⟨prefixSum k (m.1 + 1) - 1,
      by have := hpre_pos m; have := prefixSum_le_sum k (m.1 + 1); omega⟩
  have hφ : Function.Injective φ := fun m₁ m₂ hm ↦ by
    have hval : prefixSum k (m₁.1 + 1) = prefixSum k (m₂.1 + 1) := by
      have := congrArg Fin.val hm; dsimp only [φ] at this
      have := hpre_pos m₁; have := hpre_pos m₂; omega
    rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
    · exact absurd hval (prefixSum_lt_prefixSum_of_lt hk (Nat.add_lt_add_right hlt 1) m₂.isLt).ne
    · exact Fin.ext heq
    · exact absurd hval.symm
        (prefixSum_lt_prefixSum_of_lt hk (Nat.add_lt_add_right hgt 1) m₁.isLt).ne
  rw [rationalDeform_def, rationalDeform_def, boxIntegral_cast hrep]
  refine boxIntegral_mono_on
    (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n k))
    (integrableOn_box_of_continuous (by fun_prop)) fun x hx ↦ ?_
  rw [rationalDeformIntegrand_def, rationalDeformIntegrand_def, ← (finCongr hlen).symm.prod_comp]
  have hrep_pre : ∀ j : Fin k.sum,
      prefixSum (List.replicate k.sum 1) (((finCongr hlen).symm j).1 + 1) = j.1 + 1 := fun j ↦ by
    simp only [prefixSum_def, finCongr_symm, finCongr_apply, Fin.val_cast, List.take_replicate,
      List.sum_replicate, smul_eq_mul, mul_one]
    exact min_eq_left j.isLt
  rw [show (∏ m : Fin k.length, (1 + geomTailSum n (subProd x (prefixSum k (m.1 + 1))))) =
      ∏ j ∈ Finset.univ.image φ,
        (1 + geomTailSum n (subProd (fun i ↦ x (Fin.cast hrep i))
          (prefixSum (List.replicate k.sum 1) (((finCongr hlen).symm j).1 + 1)))) by
    rw [Finset.prod_image fun a _ b _ hab ↦ hφ hab]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [hrep_pre (φ m), subProd_cast hrep,
        show (φ m).1 + 1 = prefixSum k (m.1 + 1) by dsimp only [φ]; have := hpre_pos m; omega]]
  refine Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun j _ ↦ by rw [hrep_pre, subProd_cast hrep]; linarith
      [geomTailSum_nonneg (n := n) (subProd_nonneg_of_mem_box hx (j.1 + 1))])
    (fun j _ _ ↦ by rw [hrep_pre, subProd_cast hrep]; linarith
      [geomTailSum_nonneg (n := n) (subProd_nonneg_of_mem_box hx (j.1 + 1))])

private lemma boxIntegral_one_geomTailSum_mul (n : ℕ) (u : ℝ) :
    boxIntegral 1 (fun y ↦ geomTailSum n (u * y 0)) =
      ∑ j ∈ Finset.Icc 1 n, u ^ j / ((j : ℝ) + 1) := by
  rw [show (fun y : Fin 1 → ℝ ↦ geomTailSum n (u * y 0)) =
      fun y ↦ ∑ j ∈ Finset.Icc 1 n, u ^ j * y 0 ^ j by ext y; simp [geomTailSum_def, mul_pow],
    boxIntegral_def, integral_finsetSum _ fun j _ ↦ integrableOn_box_of_continuous (by fun_prop)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change boxIntegral 1 (fun y ↦ u ^ j * y 0 ^ j) = _
  rw [boxIntegral_const_mul, boxIntegral_one, integral_pow]; simp [div_eq_mul_inv]

private lemma boxIntegral_one_geomTailSum_mul_le {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    boxIntegral 1 (fun y ↦ geomTailSum n (u * y 0)) ≤ (n : ℝ) * u / 2 := by
  rw [boxIntegral_one_geomTailSum_mul]
  calc ∑ j ∈ Finset.Icc 1 n, u ^ j / ((j : ℝ) + 1)
      ≤ ∑ _j ∈ Finset.Icc 1 n, u / 2 := Finset.sum_le_sum fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact div_le_div₀ (by linarith [hu.1]) (by simpa using pow_le_pow_of_le_one hu.1 hu.2 hj1)
          (by positivity) (by exact_mod_cast Nat.succ_le_succ hj1)
    _ = (n : ℝ) * u / 2 := by simp [Nat.card_Icc]; ring

private lemma rationalDeform_replicate_one_succ_sub (n r : ℕ) :
    rationalDeform n (List.replicate (r + 1) 1) - rationalDeform n (List.replicate r 1) =
      boxIntegral r (fun x ↦
        (∏ i : Fin r, (1 + geomTailSum n (subProd x (i.1 + 1)))) *
          boxIntegral 1 (fun y ↦ geomTailSum n (subProd x r * y 0))) := by
  have hrep : (List.replicate r 1).sum = r := by simp
  have hsum : (List.replicate r 1).sum + 1 = r + 1 := by simp [hrep]
  have hlenr : (List.replicate r 1).length = r := by simp
  rw [List.replicate_succ', rationalDeform_append_singleton_sub, boxIntegral_cast hsum]
  have hcast : (fun z : Fin (r + 1) → ℝ ↦
      rationalDeformIntegrand n (List.replicate r 1)
        (fun i ↦ z (Fin.cast hsum (Fin.castAdd 1 i))) *
        geomTailSum n (subProd (fun i ↦ z (Fin.cast hsum i)) ((List.replicate r 1).sum + 1))) =
      fun z ↦ (∏ i : Fin r, (1 + geomTailSum n (subProd (fun j ↦ z (Fin.castAdd 1 j))
        (i.1 + 1)))) * geomTailSum n (subProd z (r + 1)) := by
    ext z
    rw [rationalDeformIntegrand_def, ← (finCongr hlenr).symm.prod_comp]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) (by rw [subProd_cast hsum, hrep])
    have hpre : prefixSum (List.replicate r 1) (((finCongr hlenr).symm i).1 + 1) = i.1 + 1 := by
      simp only [prefixSum_def, finCongr_symm, finCongr_apply, Fin.val_cast,
        List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one]
      exact min_eq_left i.isLt
    rw [hpre]
    congr 2
    rw [subProd_def, subProd_def, ← (finCongr hrep).symm.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]; rfl
  rw [hcast, boxIntegral_add_of_continuousOn (Continuous.continuousOn (by fun_prop))]
  refine boxIntegral_congr_box fun x _ ↦ ?_
  rw [show (fun y : Fin 1 → ℝ ↦
      (∏ i : Fin r, (1 + geomTailSum n (subProd (fun j ↦ Fin.append x y (Fin.castAdd 1 j))
        (i.1 + 1)))) * geomTailSum n (subProd (Fin.append x y) (r + 1))) =
      fun y ↦ (∏ i : Fin r, (1 + geomTailSum n (subProd x (i.1 + 1)))) *
        geomTailSum n (subProd x r * y 0) by
    ext y
    rw [show (fun j : Fin r ↦ Fin.append x y (Fin.castAdd 1 j)) = x by
        ext j; simp [Fin.append_left],
      show subProd (Fin.append x y) (r + 1) = subProd x r * y 0 by
        rw [subProd_append_add, subProd_eq_prod_of_le y le_rfl, Fin.prod_univ_one]],
    boxIntegral_const_mul]

/-- For $n \ge 1$ and $N \in \mathbb{N}$, $T_n(\{1\}^N) \le 1 + n e^{2n}$. -/
theorem rationalDeform_replicate_one_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    rationalDeform n (List.replicate N 1) ≤ 1 + (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
  let M : ℕ → ℝ := fun r ↦ rationalDeform n (List.replicate r 1)
  have hstep : ∀ r : ℕ, M (r + 1) - M r ≤ (n : ℝ) * Real.exp (2 * (n : ℝ)) / 2 ^ (r + 1) := by
    intro r; dsimp only [M]; rw [rationalDeform_replicate_one_succ_sub]
    cases r with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, subProd_zero, boxIntegral_const]
      have hle : boxIntegral 1 (fun y ↦ geomTailSum n (y 0)) ≤ (n : ℝ) / 2 := by
        simpa using boxIntegral_one_geomTailSum_mul_le (n := n) (u := 1) ⟨zero_le_one, le_rfl⟩
      have hmul : (n : ℝ) ≤ (n : ℝ) * Real.exp (2 * (n : ℝ)) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
      linarith
    | succ r' =>
      let r := r' + 1
      have hmono : boxIntegral r (fun x ↦
          (∏ i : Fin r, (1 + geomTailSum n (subProd x (i.1 + 1)))) *
            boxIntegral 1 (fun y ↦ geomTailSum n (subProd x r * y 0))) ≤
          ((n : ℝ) / 2) * boxIntegral r (fun x ↦
            (∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x r) ^ 1) := by
        rw [← boxIntegral_const_mul]
        refine boxIntegral_mono_on ?_ (integrableOn_box_of_continuous (by fun_prop)) fun x hx ↦ ?_
        · simp_rw [boxIntegral_one_geomTailSum_mul]
          exact integrableOn_box_of_continuous (by fun_prop)
        · have hprod_le : (∏ i : Fin r, (1 + geomTailSum n (subProd x (i.1 + 1)))) ≤
              ∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1)) :=
            Finset.prod_le_prod₀
              (fun i _ ↦ by
                have h0 := geomTailSum_nonneg (n := n) (subProd_nonneg_of_mem_box hx (i.1 + 1))
                linarith)
              (fun i _ ↦ add_le_add le_rfl (geomTailSum_le_mul_of_mem_Icc n
                ⟨subProd_nonneg_of_mem_box hx _, subProd_le_one_of_mem_box hx _⟩))
          have htail := boxIntegral_one_geomTailSum_mul_le (n := n)
            ⟨subProd_nonneg_of_mem_box hx r, subProd_le_one_of_mem_box hx r⟩
          have htail0 : 0 ≤ boxIntegral 1 (fun y ↦ geomTailSum n (subProd x r * y 0)) :=
            boxIntegral_nonneg_of_nonneg fun y hy ↦ geomTailSum_nonneg
              (mul_nonneg (subProd_nonneg_of_mem_box hx r) (mem_box_iff.mp hy 0).1)
          have hprod0 : 0 ≤ ∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1)) :=
            Finset.prod_nonneg fun i _ ↦ by
              have h0 := mul_nonneg (Nat.cast_nonneg n) (subProd_nonneg_of_mem_box hx (i.1 + 1))
              linarith
          calc _ ≤ (∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1))) *
                  ((n : ℝ) * subProd x r / 2) := mul_le_mul hprod_le htail htail0 hprod0
            _ = (n : ℝ) / 2 * ((∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1))) *
                  (subProd x r) ^ 1) := by ring
      have hlt := boxIntegral_subProd_prod_lt (r := r + 1) (by omega) 1 (u := (n : ℝ))
        (by exact_mod_cast hn)
      calc _ ≤ ((n : ℝ) / 2) * boxIntegral r (fun x ↦
              (∏ i : Fin r, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x r) ^ 1) := hmono
        _ ≤ ((n : ℝ) / 2) * (Real.exp (((1 : ℕ) + 1 : ℝ) * (n : ℝ)) /
              ((1 : ℕ) + 1 : ℝ) ^ r) := (mul_lt_mul_of_pos_left hlt (by positivity)).le
        _ = (n : ℝ) * Real.exp (2 * (n : ℝ)) / 2 ^ (r + 1) := by
            norm_num; rw [pow_succ']; ring
  have hgeom : ∀ k : ℕ, ∑ r ∈ Finset.range k, (1 / 2 : ℝ) ^ (r + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    intro k; induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  calc M N = M 0 + ∑ r ∈ Finset.range N, (M (r + 1) - M r) := by
        rw [Finset.sum_range_sub M N]; ring
    _ = 1 + ∑ r ∈ Finset.range N, (M (r + 1) - M r) := by simp [M]
    _ ≤ 1 + ∑ r ∈ Finset.range N, (n : ℝ) * Real.exp (2 * (n : ℝ)) / 2 ^ (r + 1) := by
        gcongr with r _; exact hstep r
    _ = 1 + (n : ℝ) * Real.exp (2 * (n : ℝ)) * (1 - (1 / 2 : ℝ) ^ N) := by
        rw [← hgeom, Finset.mul_sum]
        exact congrArg (1 + ·) (Finset.sum_congr rfl fun r _ ↦ by
          rw [one_div, inv_pow, ← div_eq_mul_inv])
    _ ≤ 1 + (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
        have hle1 : 1 - (1 / 2 : ℝ) ^ N ≤ 1 := sub_le_self _ (by positivity)
        have hnn : 0 ≤ (n : ℝ) * Real.exp (2 * (n : ℝ)) := by positivity
        linarith [mul_le_mul_of_nonneg_left hle1 hnn]

/-- The limiting functional $\eta_n(k) = \lim_{r \to \infty} T_n(k_0, \dots, k_{r-1})$ on
infinite index sequences $k : \mathbb{N} \to \mathbb{N}$. -/
noncomputable def eta (n : ℕ) (k : ℕ → ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i))

/-- Definitional characterization of `eta`. -/
theorem eta_def (n : ℕ) (k : ℕ → ℕ) :
    eta n k =
      Filter.limUnder Filter.atTop (fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i)) :=
  rfl

@[simp, grind =]
theorem eta_zero (k : ℕ → ℕ) : eta 0 k = 1 := by
  rw [eta_def]; simp_rw [rationalDeform_zero]; exact tendsto_const_nhds.limUnder_eq

private lemma rationalDeform_prefix_monotone (n : ℕ) (k : ℕ → ℕ) :
    Monotone (fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  rw [show (List.ofFn fun i : Fin (r + 1) ↦ k i) = (List.ofFn fun i : Fin r ↦ k i) ++ [k r] by
    rw [List.ofFn_succ', List.concat_eq_append]; rfl]
  exact rationalDeform_le_append_singleton n _ (k r)

private lemma rationalDeform_prefix_le_bound (n : ℕ) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) (r : ℕ) :
    rationalDeform n (List.ofFn fun i : Fin r ↦ k i) ≤
      1 + (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hk' : ∀ c ∈ List.ofFn fun i : Fin r ↦ k i, 1 ≤ c := fun c hc ↦ by
      rw [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact hk i.1
    exact (rationalDeform_le_replicate_one n hk').trans (rationalDeform_replicate_one_le hn _)

private lemma bddAbove_rationalDeform_prefix (n : ℕ) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    BddAbove (Set.range fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i)) :=
  ⟨1 + (n : ℝ) * Real.exp (2 * (n : ℝ)),
    by rintro _ ⟨r, rfl⟩; exact rationalDeform_prefix_le_bound n hk r⟩

/-- For any sequence $k : \mathbb{N} \to \mathbb{N}$ with $k_i \ge 1$, the prefix rational
deformations $T_n(k_0, \dots, k_{r-1})$ converge to $\eta_n(k)$. -/
theorem tendsto_rationalDeform_eta (n : ℕ) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Filter.Tendsto (fun r ↦ rationalDeform n (List.ofFn fun i : Fin r ↦ k i))
      Filter.atTop (𝓝 (eta n k)) := by
  rw [eta_def]
  exact tendsto_nhds_limUnder
    ⟨_, tendsto_atTop_ciSup (rationalDeform_prefix_monotone n k)
      (bddAbove_rationalDeform_prefix n hk)⟩

/-- Characterization of $\eta_n(k)$ as the supremum of prefix deformations when $k_i \ge 1$. -/
theorem eta_eq_iSup (n : ℕ) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    eta n k = ⨆ r : ℕ, rationalDeform n (List.ofFn fun i : Fin r ↦ k i) :=
  tendsto_nhds_unique (tendsto_rationalDeform_eta n hk)
    (tendsto_atTop_ciSup (rationalDeform_prefix_monotone n k)
      (bddAbove_rationalDeform_prefix n hk))

/-- Every finite prefix deformation $T_n(k_0, \dots, k_{r-1})$ is strictly less than $\eta_n(k)$
when $n \ge 1$ and $k_i \ge 1$. -/
theorem rationalDeform_prefix_lt_eta {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i)
    (r : ℕ) :
    rationalDeform n (List.ofFn fun i : Fin r ↦ k i) < eta n k := by
  rw [eta_eq_iSup n hk]
  exact lt_of_lt_of_le (rationalDeform_strictMono_prefix hn hk (Nat.lt_succ_self r))
    (le_ciSup (bddAbove_rationalDeform_prefix n hk) (r + 1))

/-- For $n \ge 1$ and $k_i \ge 1$, $1 < \eta_n(k)$. -/
theorem one_lt_eta {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) : 1 < eta n k := by
  simpa using rationalDeform_prefix_lt_eta hn hk 0

/-- For all $n \in \mathbb{N}$ and $k_i \ge 1$, $\eta_n(k) \le 1 + n e^{2n}$. -/
theorem eta_le_one_add_mul_exp (n : ℕ) {k : ℕ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    eta n k ≤ 1 + (n : ℝ) * Real.exp (2 * (n : ℝ)) := by
  rw [eta_eq_iSup n hk]; exact ciSup_le (rationalDeform_prefix_le_bound n hk)

end LimitingBounds

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
