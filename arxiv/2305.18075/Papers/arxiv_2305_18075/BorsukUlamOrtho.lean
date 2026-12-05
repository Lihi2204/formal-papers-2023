module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import PaperLib.Topology.BorsukUlam.OctahedralTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Borsuk–Ulam Construction of Orthogonal Sine Modes

This module formalizes the odd sphere-map definition, the Borsuk–Ulam zero theorem, and the
inductive construction of $d$ pairwise $L^2(\Omega)$-orthogonal sine modes
$v_l(x) = \sin(\langle \omega_l, x \rangle)$ with $\|\omega_l\|^4 = \lambda$ on a finite-measure
domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$), together with strict positivity of their
$L^2(\Omega)$-norms and linear independence on nonempty open finite-volume domains.

## Main declarations

* `Papers.arxiv_2305_18075.IsOddSphereMap`: continuity and oddness $g(\theta) = -g(-\theta)$
  for a map $g : \mathbb{S}^n \to \mathbb{R}^n$ using native sphere negation $-\theta$.
* `Papers.arxiv_2305_18075.exists_zero_of_isOddSphereMap`: the Borsuk–Ulam zero theorem for odd
  continuous maps $\mathbb{S}^n \to \mathbb{R}^n$.
* `Papers.arxiv_2305_18075.continuous_setIntegral_mul_sin_inner` and
  `Papers.arxiv_2305_18075.setIntegral_mul_sin_inner_neg`: dominated-convergence continuity and
  oddness of $\theta \mapsto \int_\Omega v(x) \sin(r \langle \theta, x \rangle)\,dx$.
* `Papers.arxiv_2305_18075.exists_unit_orthogonal_sin_step`,
  `Papers.arxiv_2305_18075.exists_orthogonal_sin_vectors`,
  `Papers.arxiv_2305_18075.norm_sq_eq_sqrt_of_norm_pow_four_eq`, and
  `Papers.arxiv_2305_18075.ne_zero_of_norm_pow_four_eq`: inductive Borsuk–Ulam construction of
  $d$ pairwise orthogonal sine modes with $\|\omega_l\|^4 = \lambda$.
* `Papers.arxiv_2305_18075.setIntegral_sin_inner_sq_pos` and
  `Papers.arxiv_2305_18075.linearIndependent_sin_inner_of_orthogonal`: positivity of
  $\int_\Omega \sin^2(\langle \omega, x \rangle)\,dx$ and a.e. linear independence of pairwise
  orthogonal nonzero sine modes on nonempty open finite-volume domains.

## Source correspondence

* Source: `arXiv:2305.18075v1` (`ineq_biLap_final.tex`, Subsection 2.3)
* Definition 2.4: `Papers.arxiv_2305_18075.IsOddSphereMap`,
  `Papers.arxiv_2305_18075.isOddSphereMap_def`, `Papers.arxiv_2305_18075.isOddSphereMap_iff`,
  `Papers.arxiv_2305_18075.IsOddSphereMap.map_neg`.
* Proposition 2.5: `Papers.arxiv_2305_18075.exists_zero_of_isOddSphereMap`.
* Lemma 2.6, Equation (2.6):
  `Papers.arxiv_2305_18075.exists_unit_orthogonal_sin_step`,
  `Papers.arxiv_2305_18075.exists_orthogonal_sin_vectors`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_18075

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

section AntipodalAndBorsukUlam

/-- A map $g : \mathbb{S}^n \to \mathbb{R}^n$ is odd (`IsOddSphereMap`) if it is continuous and
satisfies $g(\theta) = -g(-\theta)$ for every $\theta \in \mathbb{S}^n$. -/
def IsOddSphereMap {n : ℕ}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous g ∧ ∀ θ, g θ = -g (-θ)

lemma isOddSphereMap_def {n : ℕ}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)) :
    IsOddSphereMap g = (Continuous g ∧ ∀ θ, g θ = -g (-θ)) :=
  rfl

@[simp, grind =]
lemma isOddSphereMap_iff {n : ℕ}
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)) :
    IsOddSphereMap g ↔ Continuous g ∧ ∀ θ, g θ = -g (-θ) :=
  Iff.rfl

/-- An odd sphere map satisfies $g(-\theta) = -g(\theta)$ for every $\theta \in \mathbb{S}^n$. -/
lemma IsOddSphereMap.map_neg {n : ℕ}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hg : IsOddSphereMap g) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    g (-θ) = -g θ := by
  have h := hg.2 (-θ)
  rwa [neg_neg] at h

/-- Borsuk–Ulam theorem for odd continuous maps: every continuous odd map
$g : \mathbb{S}^n \to \mathbb{R}^n$ vanishes at some point $\theta_\star \in \mathbb{S}^n$. -/
theorem exists_zero_of_isOddSphereMap {n : ℕ}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)}
    (hg : IsOddSphereMap g) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g θ = 0 :=
  exists_zero_of_continuous_odd_sphere_euclidean le_rfl hg.1 hg.map_neg

end AntipodalAndBorsukUlam

section SineIntegrals

private lemma continuous_sin_inner {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin ⟪ω, x⟫_ℝ) :=
  Real.continuous_sin.comp (continuous_const.inner continuous_id)

private lemma integrableOn_sin_inner {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfin : volume Ω < ⊤) (ω : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin ⟪ω, x⟫_ℝ) Ω volume := by
  refine Measure.integrableOn_of_bounded hfin.ne
    (continuous_sin_inner ω).aestronglyMeasurable (M := 1) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- For an integrable function $v$ on a set $\Omega \subset \mathbb{R}^d$ and any
$r \in \mathbb{R}$, the parameter-dependent integral
$\theta \mapsto \int_\Omega v(x) \sin(r \langle \theta, x \rangle)\,dx$ is continuous on
$\mathbb{R}^d$. -/
theorem continuous_setIntegral_mul_sin_inner {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IntegrableOn v Ω volume) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Ω, v x * Real.sin (r * ⟪θ, x⟫_ℝ)) := by
  refine continuous_of_dominated (bound := fun x ↦ ‖v x‖) ?_ ?_ hv.norm ?_
  · intro θ
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (r * ⟪θ, x⟫_ℝ)) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id))
    exact hv.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · intro θ
    filter_upwards with x
    rw [norm_mul, Real.norm_eq_abs]
    calc
      ‖v x‖ * |Real.sin (r * ⟪θ, x⟫_ℝ)| ≤ ‖v x‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (norm_nonneg _)
      _ = ‖v x‖ := mul_one _
  · filter_upwards with x
    exact continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_id.inner continuous_const)))

/-- Negating the frequency direction $\theta$ negates the integral
$\int_\Omega v(x) \sin(r \langle \theta, x \rangle)\,dx$. -/
theorem setIntegral_mul_sin_inner_neg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (r : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, v x * Real.sin (r * ⟪-θ, x⟫_ℝ) = -(∫ x in Ω, v x * Real.sin (r * ⟪θ, x⟫_ℝ)) := by
  rw [← integral_neg]
  congr 1
  ext x
  rw [inner_neg_left, mul_neg, Real.sin_neg, mul_neg]

end SineIntegrals

section OrthogonalSineModes

/-- Inductive Borsuk–Ulam step: given $m < d$ vectors $\omega_0, \dots, \omega_{m-1}$ in
$\mathbb{R}^d$ ($d \ge 2$), a finite-volume set $\Omega \subset \mathbb{R}^d$, and
$r \in \mathbb{R}$, there exists a unit vector $\theta \in \mathbb{S}^{d-1}$ such that
$\int_\Omega \sin(\langle \omega_i, x \rangle) \sin(r \langle \theta, x \rangle)\,dx = 0$ for all
$i \in \mathrm{Fin}\,m$. -/
theorem exists_unit_orthogonal_sin_step {d m : ℕ} (hd : 2 ≤ d) (hm : m < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hfin : volume Ω < ⊤) (r : ℝ)
    (ω : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ i : Fin m, ∫ x in Ω, Real.sin ⟪ω i, x⟫_ℝ * Real.sin (r * ⟪θ.1, x⟫_ℝ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (Fin m → ℝ) := fun θ i ↦
    ∫ x in Ω, Real.sin ⟪ω i, x⟫_ℝ * Real.sin (r * ⟪θ.1, x⟫_ℝ)
  have hψ_cont : Continuous ψ :=
    continuous_pi fun i ↦
      (continuous_setIntegral_mul_sin_inner r (integrableOn_sin_inner hfin (ω i))).comp
        continuous_subtype_val
  have hψ_odd : ∀ θ, ψ (-θ) = -ψ θ := fun θ ↦ by
    ext i
    exact setIntegral_mul_sin_inner_neg r (fun x ↦ Real.sin ⟪ω i, x⟫_ℝ) θ.1
  obtain ⟨θ, hθ⟩ := exists_zero_of_continuous_odd_sphere (by omega : m ≤ n) hψ_cont hψ_odd
  exact ⟨θ, fun i ↦ congrFun hθ i⟩

/-- If a Euclidean vector satisfies $\|v\|^4 = \lambda$, then $\|v\|^2 = \sqrt{\lambda}$. -/
theorem norm_sq_eq_sqrt_of_norm_pow_four_eq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (h : ‖v‖ ^ 4 = lam) : ‖v‖ ^ 2 = Real.sqrt lam := by
  have hsq : (‖v‖ ^ 2) ^ 2 = lam := by
    calc
      (‖v‖ ^ 2) ^ 2 = ‖v‖ ^ 4 := by ring
      _ = lam := h
  rw [← hsq, Real.sqrt_sq (sq_nonneg ‖v‖)]

/-- Any Euclidean vector with $\|v\|^4 = \lambda > 0$ is nonzero. -/
theorem ne_zero_of_norm_pow_four_eq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hlam : 0 < lam) (h : ‖v‖ ^ 4 = lam) : v ≠ 0 := by
  intro hv
  rw [hv, norm_zero, zero_pow (by decide : 4 ≠ 0)] at h
  linarith

private lemma exists_orthogonal_sin_prefix {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hfin : volume Ω < ⊤) {lam : ℝ} (hlam : 0 < lam) :
    ∀ m : ℕ, m ≤ d →
      ∃ ω : Fin m → EuclideanSpace ℝ (Fin d),
        (∀ l, ‖ω l‖ ^ 4 = lam) ∧
        ∀ i j : Fin m, i ≠ j →
          ∫ x in Ω, Real.sin ⟪ω i, x⟫_ℝ * Real.sin ⟪ω j, x⟫_ℝ = 0
  | 0, _ => ⟨Fin.elim0, fun l ↦ l.elim0, fun i ↦ i.elim0⟩
  | m + 1, hm => by
    obtain ⟨ω₀, hnorm₀, hortho₀⟩ :=
      exists_orthogonal_sin_prefix hd hfin hlam m (Nat.le_of_succ_le hm)
    let r : ℝ := Real.sqrt (Real.sqrt lam)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr4 : r ^ 4 = lam := by
      have hsq1 : r ^ 2 = Real.sqrt lam := Real.sq_sqrt (Real.sqrt_nonneg lam)
      calc
        r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (Real.sqrt lam) ^ 2 := by rw [hsq1]
        _ = lam := Real.sq_sqrt hlam.le
    obtain ⟨θ, hθ⟩ := exists_unit_orthogonal_sin_step hd (Nat.lt_of_succ_le hm) hfin r ω₀
    let ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc ω₀ (r • θ.1)
    have hnorm_last : ‖r • θ.1‖ ^ 4 = lam := by
      rw [norm_smul, Real.norm_of_nonneg hr_nonneg, mem_sphere_zero_iff_norm.mp θ.2, mul_one, hr4]
    refine ⟨ω, ?_, ?_⟩
    · intro l
      refine Fin.lastCases ?_ ?_ l
      · simpa [ω] using hnorm_last
      · intro i
        simpa [ω] using hnorm₀ i
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij
          exact (hij rfl).elim
        · intro j₀ _
          have h := hθ j₀
          simp only [ω, Fin.snoc_last, Fin.snoc_castSucc, inner_smul_left, RCLike.conj_to_real]
          simpa [mul_comm] using h
      · intro i₀
        refine Fin.lastCases ?_ ?_ j
        · intro _
          have h := hθ i₀
          simpa [ω, Fin.snoc_last, Fin.snoc_castSucc, inner_smul_left, RCLike.conj_to_real] using h
        · intro j₀ hij
          have hij₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
          simpa [ω, Fin.snoc_castSucc] using hortho₀ i₀ j₀ hij₀

/-- Construction of $d$ mutually $L^2(\Omega)$-orthogonal sine modes: for $d \ge 2$, a
finite-volume set $\Omega \subset \mathbb{R}^d$, and $\lambda > 0$, there exist $d$ vectors
$\omega_l \in \mathbb{R}^d$ with $\|\omega_l\|^4 = \lambda$ such that the functions
$v_l(x) = \sin(\langle \omega_l, x \rangle)$ satisfy $\int_\Omega v_i(x) v_j(x)\,dx = 0$ for all
$i \ne j$. -/
theorem exists_orthogonal_sin_vectors {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hfin : volume Ω < ⊤) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ω : Fin d → EuclideanSpace ℝ (Fin d),
      (∀ l, ‖ω l‖ ^ 4 = lam) ∧
      ∀ i j : Fin d, i ≠ j →
        ∫ x in Ω, Real.sin ⟪ω i, x⟫_ℝ * Real.sin ⟪ω j, x⟫_ℝ = 0 :=
  exists_orthogonal_sin_prefix hd hfin hlam d le_rfl

end OrthogonalSineModes

section PositivityAndLinearIndependence

private lemma exists_sin_inner_ne_zero_in_open {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ≠ 0) :
    ∃ y ∈ Ω, Real.sin ⟪ω, y⟫_ℝ ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases h0 : Real.sin ⟪ω, x₀⟫_ℝ ≠ 0
  · exact ⟨x₀, hx₀, h0⟩
  · push Not at h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    let t : ℝ := min (ε / (2 * ‖ω‖)) (1 / ‖ω‖ ^ 2)
    have ht_pos : 0 < t := lt_min (div_pos hε (by positivity)) (div_pos one_pos (by positivity))
    have ht_lt_pi : t * ‖ω‖ ^ 2 < Real.pi := by
      have h1 : t * ‖ω‖ ^ 2 ≤ 1 := by
        calc
          t * ‖ω‖ ^ 2 ≤ (1 / ‖ω‖ ^ 2) * ‖ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ‖ω‖)
          _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hω_pos.ne')
      linarith [Real.pi_gt_three]
    let y : EuclideanSpace ℝ (Fin d) := x₀ + t • ω
    have hy_mem : y ∈ Ω := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc
        t * ‖ω‖ ≤ (ε / (2 * ‖ω‖)) * ‖ω‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hω_pos.le
        _ = ε / 2 := by field_simp [hω_pos.ne']
        _ < ε := half_lt_self hε
    refine ⟨y, hy_mem, ?_⟩
    have hinner : ⟪ω, y⟫_ℝ = ⟪ω, x₀⟫_ℝ + t * ‖ω‖ ^ 2 := by
      simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner, Real.sin_add, h0, zero_mul, zero_add]
    have hcos_ne : Real.cos ⟪ω, x₀⟫_ℝ ≠ 0 := by
      intro hcos
      have h1 := Real.sin_sq_add_cos_sq ⟪ω, x₀⟫_ℝ
      rw [h0, hcos] at h1
      norm_num at h1
    have hsin_pos : 0 < Real.sin (t * ‖ω‖ ^ 2) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht_pos (sq_pos_of_pos hω_pos)) ht_lt_pi
    exact mul_ne_zero hcos_ne hsin_pos.ne'

/-- On any nonempty open finite-volume set $\Omega \subset \mathbb{R}^d$, every nonzero frequency
$\omega \ne 0$ satisfies $\int_\Omega \sin^2(\langle \omega, x \rangle)\,dx > 0$. -/
theorem setIntegral_sin_inner_sq_pos {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hfin : volume Ω < ⊤)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ≠ 0) :
    0 < ∫ x in Ω, (Real.sin ⟪ω, x⟫_ℝ) ^ 2 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (Real.sin ⟪ω, x⟫_ℝ) ^ 2
  have hf_cont : Continuous f := (continuous_sin_inner ω).pow 2
  have hf_int : IntegrableOn f Ω volume := by
    refine Measure.integrableOn_of_bounded hfin.ne hf_cont.aestronglyMeasurable (M := 1) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      (Real.sin ⟪ω, x⟫_ℝ) ^ 2 = |Real.sin ⟪ω, x⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2
      _ = 1 := one_pow 2
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hf_int]
  obtain ⟨y, hyΩ, hys⟩ := exists_sin_inner_ne_zero_in_open hopen hne hω
  exact (hf_cont.isOpen_support.inter hopen).measure_pos volume ⟨y, pow_ne_zero 2 hys, hyΩ⟩

/-- Pairwise $L^2(\Omega)$-orthogonal sine modes with nonzero frequencies are linearly independent
in $L^2(\Omega)$ (i.e. a.e. on $\Omega$) whenever $\Omega \subset \mathbb{R}^d$ is open, nonempty,
and has finite volume. -/
theorem linearIndependent_sin_inner_of_orthogonal {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hfin : volume Ω < ⊤)
    {ω : Fin d → EuclideanSpace ℝ (Fin d)} (hω : ∀ l, ω l ≠ 0)
    (hortho : ∀ i j : Fin d, i ≠ j →
      ∫ x in Ω, Real.sin ⟪ω i, x⟫_ℝ * Real.sin ⟪ω j, x⟫_ℝ = 0)
    {c : Fin d → ℝ}
    (hc : ∀ᵐ x ∂volume.restrict Ω, ∑ l : Fin d, c l * Real.sin ⟪ω l, x⟫_ℝ = 0) :
    ∀ l : Fin d, c l = 0 := by
  intro i
  have hprod_ae :
      ∀ᵐ x ∂volume.restrict Ω,
        (∑ l : Fin d, c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ)) = 0 := by
    filter_upwards [hc] with x hx
    calc
      ∑ l : Fin d, c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ)
          = (∑ l : Fin d, c l * Real.sin ⟪ω l, x⟫_ℝ) * Real.sin ⟪ω i, x⟫_ℝ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
      _ = 0 * Real.sin ⟪ω i, x⟫_ℝ := by rw [hx]
      _ = 0 := zero_mul _
  have hint_term : ∀ l : Fin d,
      IntegrableOn (fun x ↦ c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ)) Ω volume := by
    intro l
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
        c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ)) :=
      continuous_const.mul ((continuous_sin_inner (ω l)).mul (continuous_sin_inner (ω i)))
    refine Measure.integrableOn_of_bounded hfin.ne hcont.aestronglyMeasurable (M := |c l|) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |c l| * (|Real.sin ⟪ω l, x⟫_ℝ| * |Real.sin ⟪ω i, x⟫_ℝ|)
          ≤ |c l| * (1 * 1) := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_sin_le_one _
      _ = |c l| := by ring
  have hzero :
      (∑ l : Fin d, c l * ∫ x in Ω, Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ) = 0 := by
    calc
      ∑ l : Fin d, c l * ∫ x in Ω, Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ
          = ∑ l : Fin d, ∫ x in Ω, c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [integral_const_mul]
      _ = ∫ x in Ω, ∑ l : Fin d, c l * (Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ) := by
            rw [integral_finsetSum _ fun l _ ↦ hint_term l]
      _ = ∫ x in Ω, (0 : ℝ) := integral_congr_ae hprod_ae
      _ = 0 := integral_zero _ _
  have hsingle :
      (∑ l : Fin d, c l * ∫ x in Ω, Real.sin ⟪ω l, x⟫_ℝ * Real.sin ⟪ω i, x⟫_ℝ) =
        c i * ∫ x in Ω, (Real.sin ⟪ω i, x⟫_ℝ) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [sq]
    · intro l _ hli
      rw [hortho l i hli, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsingle] at hzero
  have hpos := setIntegral_sin_inner_sq_pos hopen hne hfin (hω i)
  exact (mul_eq_zero.mp hzero).resolve_right hpos.ne'

end PositivityAndLinearIndependence

end Papers.arxiv_2305_18075
