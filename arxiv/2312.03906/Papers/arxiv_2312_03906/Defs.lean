module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions for the Restricted Independent Set Polytope and Its Discretization

Core definitions and basic API for the independent set polytope $\mathcal{P}_{\mathrm{IS}}(G)$,
its restricted variant $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$, Lebesgue volume, the correlation
decay threshold $\alpha_\Delta$, relaxed independent sets $\mathcal{D}_{\mathrm{IS}}(G,\alpha,N)$,
partition functions $Z(G, \beta)$, and marginal probabilities $x(G, v \leftarrow n, \beta)$.

## Main declarations

- `indepSetPolytope`, `restrictedIndepSetPolytope`, `polytopeVolume`: independent set polytope,
  restricted polytope, and Lebesgue volume on `V → ℝ`, with measurability, finiteness, positivity,
  and the trivial formula for `1 / 2 ≤ α`.
- `corrDecayFactor`, `alphaThreshold`: the contraction factor function and correlation decay
  threshold $\alpha_\Delta \in (0, 1/2)$ for maximum degree $\Delta \ge 1$.
- `allowedUpper`, `alphaFloor`, `allowedRange`, `IsRelaxedIndepSet`, `relaxedIndepSetFinset`,
  `IsFeasibleAssign`, `partitionFn`, `marginalProb`, `maxNeighborConstraint`: discretized counting
  measure, feasibility characterization, and Gibbs marginal probabilities.

## Source correspondence

- `sections/definitions.tex`: equations (1)–(3), marginal definition, and restriction setup.

## Formalization Notes

- Equation `\label{bound-alpha}` (`sections/definitions.tex:26`) writes exponent `d` in place of
  `\Delta`; `corrDecayFactor Δ α` uses the intended maximum degree `Δ`.
-/

public section

namespace Papers.arxiv_2312_03906

open MeasureTheory Set

/-! ### 1. Independent Set Polytopes and Lebesgue Volume -/

section Polytope

variable {V : Type*}

/-- The independent set polytope $\mathcal{P}_{\mathrm{IS}}(G) \subseteq \mathbb{R}^V$,
consisting of vectors `x : V → ℝ` with `0 ≤ x v ≤ 1` for all `v` and `x u + x v ≤ 1` along
every edge of `G`. -/
def indepSetPolytope (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1}

lemma indepSetPolytope_def (G : SimpleGraph V) :
    indepSetPolytope G =
      {x : V → ℝ | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1} := by rfl

@[simp, grind =]
lemma mem_indepSetPolytope_iff {G : SimpleGraph V} {x : V → ℝ} :
    x ∈ indepSetPolytope G ↔
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1 := by rfl

/-- The $\alpha$-restricted independent set polytope $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$,
requiring `0 ≤ x v ≤ 1 - α` for every vertex `v` and `x u + x v ≤ 1` for every edge `(u, v)`. -/
def restrictedIndepSetPolytope (G : SimpleGraph V) (α : ℝ) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1 - α) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1}

lemma restrictedIndepSetPolytope_def (G : SimpleGraph V) (α : ℝ) :
    restrictedIndepSetPolytope G α =
      {x : V → ℝ | (∀ v, 0 ≤ x v ∧ x v ≤ 1 - α) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1} := by rfl

@[simp, grind =]
lemma mem_restrictedIndepSetPolytope_iff {G : SimpleGraph V} {α : ℝ} {x : V → ℝ} :
    x ∈ restrictedIndepSetPolytope G α ↔
      (∀ v, 0 ≤ x v ∧ x v ≤ 1 - α) ∧ ∀ u v, G.Adj u v → x u + x v ≤ 1 := by rfl

@[simp]
lemma restrictedIndepSetPolytope_zero (G : SimpleGraph V) :
    restrictedIndepSetPolytope G 0 = indepSetPolytope G := by
  ext x; simp

lemma restrictedIndepSetPolytope_subset_box (G : SimpleGraph V) (α : ℝ) :
    restrictedIndepSetPolytope G α ⊆ Set.univ.pi fun _ ↦ Set.Icc 0 (1 - α) :=
  fun _ hx v _ ↦ hx.1 v

lemma restrictedIndepSetPolytope_eq_box_of_half_le (G : SimpleGraph V) {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    restrictedIndepSetPolytope G α = Set.univ.pi fun _ ↦ Set.Icc 0 (1 - α) := by
  ext x
  simp only [mem_restrictedIndepSetPolytope_iff, Set.mem_univ_pi, Set.mem_Icc]
  refine ⟨fun h v ↦ h.1 v, fun h ↦ ⟨h, fun u v _ ↦ ?_⟩⟩
  linarith [(h u).2, (h v).2]

lemma box_subset_restrictedIndepSetPolytope (G : SimpleGraph V) (α : ℝ) :
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (min (1 - α) (1 / 2))) ⊆
      restrictedIndepSetPolytope G α := by
  intro x hx
  simp only [Set.mem_univ_pi, Set.mem_Icc] at hx
  refine ⟨fun v ↦ ⟨(hx v).1, (hx v).2.trans (min_le_left _ _)⟩, fun u v _ ↦ ?_⟩
  have hu := (hx u).2.trans (min_le_right _ _)
  have hv := (hx v).2.trans (min_le_right _ _)
  linarith

/-- Measurability of the restricted independent set polytope $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$
in `V → ℝ`. -/
theorem measurableSet_restrictedIndepSetPolytope [Finite V] (G : SimpleGraph V) (α : ℝ) :
    MeasurableSet (restrictedIndepSetPolytope G α) := by
  have h1 : MeasurableSet {x : V → ℝ | ∀ v, 0 ≤ x v ∧ x v ≤ 1 - α} := by
    have heq : {x : V → ℝ | ∀ v, 0 ≤ x v ∧ x v ≤ 1 - α} =
        Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (1 - α) := by
      ext x; simp [Pi.le_def, forall_and]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have h2 : MeasurableSet {x : V → ℝ | ∀ u v, G.Adj u v → x u + x v ≤ 1} := by
    have heq : {x : V → ℝ | ∀ u v, G.Adj u v → x u + x v ≤ 1} =
        ⋂ u : V, ⋂ v : V, ⋂ (_ : G.Adj u v), {x : V → ℝ | x u + x v ≤ 1} := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le ((measurable_pi_apply u).add (measurable_pi_apply v)) measurable_const
  exact h1.inter h2

section Measure

variable [Fintype V]

/-- The Lebesgue measure of $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$ is finite. -/
theorem volume_restrictedIndepSetPolytope_ne_top (G : SimpleGraph V) (α : ℝ) :
    volume (restrictedIndepSetPolytope G α) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (restrictedIndepSetPolytope_subset_box G α))
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- Real-valued Lebesgue volume of a set in `V → ℝ`. -/
noncomputable def polytopeVolume (S : Set (V → ℝ)) : ℝ :=
  (volume S).toReal

lemma polytopeVolume_def (S : Set (V → ℝ)) : polytopeVolume S = (volume S).toReal := by rfl

lemma polytopeVolume_nonneg (S : Set (V → ℝ)) : 0 ≤ polytopeVolume S :=
  ENNReal.toReal_nonneg

/-- For `α < 1`, the restricted independent set polytope has strictly positive volume. -/
theorem polytopeVolume_restrictedIndepSetPolytope_pos (G : SimpleGraph V) {α : ℝ}
    (hα : α < 1) : 0 < polytopeVolume (restrictedIndepSetPolytope G α) := by
  let r : ℝ := min (1 - α) (1 / 2)
  have hr : 0 < r := lt_min (sub_pos.mpr hα) (by norm_num)
  have hsub := box_subset_restrictedIndepSetPolytope G α
  have hvol_box : volume (Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) r) =
      ENNReal.ofReal (r ^ Fintype.card V) := by
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ]
    rw [ENNReal.ofReal_pow hr.le]
  have hle : ENNReal.ofReal (r ^ Fintype.card V) ≤ volume (restrictedIndepSetPolytope G α) :=
    hvol_box ▸ measure_mono hsub
  have htoReal : r ^ Fintype.card V ≤ polytopeVolume (restrictedIndepSetPolytope G α) := by
    rw [polytopeVolume_def, ← ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact ENNReal.toReal_mono (volume_restrictedIndepSetPolytope_ne_top G α) hle
  exact lt_of_lt_of_le (pow_pos hr _) htoReal

/-- When `1 / 2 ≤ α ≤ 1`, the edge constraints are redundant and the polytope volume is
`(1 - α) ^ Fintype.card V`. -/
theorem polytopeVolume_restrictedIndepSetPolytope_of_half_le (G : SimpleGraph V) {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) :
    polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ Fintype.card V := by
  rw [polytopeVolume_def, restrictedIndepSetPolytope_eq_box_of_half_le G hα1, volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hα2),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hα2) _)]

end Measure

end Polytope

/-! ### 2. Correlation Decay Contraction Factor and Threshold $\alpha_\Delta$ -/

section Threshold

/-- The gradient $\ell^1$ bound expression
$\frac{2d(1-\alpha)}{\alpha}\left(\frac{(1-\alpha)^d}{\alpha^d} - 1\right)$
from Equation (1) and the Bounded Gradient theorem. -/
noncomputable def corrDecayFactor (d : ℕ) (α : ℝ) : ℝ :=
  (2 * (d : ℝ) * (1 - α) / α) * (((1 - α) / α) ^ d - 1)

lemma corrDecayFactor_def (d : ℕ) (α : ℝ) :
    corrDecayFactor d α = (2 * (d : ℝ) * (1 - α) / α) * (((1 - α) / α) ^ d - 1) := by rfl

@[simp]
lemma corrDecayFactor_zero (α : ℝ) : corrDecayFactor 0 α = 0 := by
  simp [corrDecayFactor_def]

lemma corrDecayFactor_half (d : ℕ) : corrDecayFactor d (1 / 2) = 0 := by
  simp only [corrDecayFactor_def]
  norm_num

lemma corrDecayFactor_mono_degree {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    corrDecayFactor d₁ α ≤ corrDecayFactor d₂ α := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hr : 1 ≤ (1 - α) / α := by rw [one_le_div hα0]; linarith
  have hpow : ((1 - α) / α) ^ d₁ ≤ ((1 - α) / α) ^ d₂ := pow_le_pow_right₀ hr hd
  rw [corrDecayFactor_def, corrDecayFactor_def]
  have h1 : 2 * (d₁ : ℝ) * (1 - α) / α ≤ 2 * (d₂ : ℝ) * (1 - α) / α := by
    have hd' : (d₁ : ℝ) ≤ d₂ := Nat.cast_le.mpr hd
    have hmul : 2 * (d₁ : ℝ) * (1 - α) ≤ 2 * (d₂ : ℝ) * (1 - α) := by
      exact mul_le_mul_of_nonneg_right (by linarith) h1α
    exact div_le_div_of_nonneg_right hmul hα0.le
  have h2 : 0 ≤ ((1 - α) / α) ^ d₁ - 1 := sub_nonneg.mpr (one_le_pow₀ hr)
  have h3 : ((1 - α) / α) ^ d₁ - 1 ≤ ((1 - α) / α) ^ d₂ - 1 := sub_le_sub_right hpow 1
  have h4 : 0 ≤ 2 * (d₂ : ℝ) * (1 - α) / α := by positivity
  exact mul_le_mul h1 h3 h2 h4

/-- Discrete ratio contraction factor
$\frac{2d B}{A}\left(\left(\frac{B}{A}\right)^d - 1\right)$ appearing in the finite-$N$
gradient bound with $B = \lfloor (1 - \alpha) N \rfloor + 1$ and
$A = \lfloor \alpha N \rfloor + 1$. -/
noncomputable def corrDecayRatioFactor (d B A : ℕ) : ℝ :=
  (2 * (d : ℝ) * (B : ℝ) / (A : ℝ)) * (((B : ℝ) / (A : ℝ)) ^ d - 1)

lemma corrDecayRatioFactor_def (d B A : ℕ) :
    corrDecayRatioFactor d B A =
      (2 * (d : ℝ) * (B : ℝ) / (A : ℝ)) * (((B : ℝ) / (A : ℝ)) ^ d - 1) := by rfl

@[simp]
lemma corrDecayRatioFactor_zero (B A : ℕ) : corrDecayRatioFactor 0 B A = 0 := by
  simp [corrDecayRatioFactor_def]

lemma corrDecayRatioFactor_nonneg (d : ℕ) {B A : ℕ} (hAB : A ≤ B) (hA : 0 < A) :
    0 ≤ corrDecayRatioFactor d B A := by
  have hratio : (1 : ℝ) ≤ (B : ℝ) / (A : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hA)]
    exact Nat.cast_le.mpr hAB
  have hp : 0 ≤ ((B : ℝ) / (A : ℝ)) ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ hratio)
  rw [corrDecayRatioFactor_def]
  exact mul_nonneg (by positivity) hp

lemma corrDecayRatioFactor_mono_degree {d₁ d₂ B A : ℕ} (hd : d₁ ≤ d₂)
    (hAB : A ≤ B) (hA : 0 < A) :
    corrDecayRatioFactor d₁ B A ≤ corrDecayRatioFactor d₂ B A := by
  have hratio : (1 : ℝ) ≤ (B : ℝ) / (A : ℝ) := by
    rw [one_le_div (Nat.cast_pos.mpr hA)]
    exact Nat.cast_le.mpr hAB
  have hpow : ((B : ℝ) / (A : ℝ)) ^ d₁ ≤ ((B : ℝ) / (A : ℝ)) ^ d₂ := pow_le_pow_right₀ hratio hd
  rw [corrDecayRatioFactor_def, corrDecayRatioFactor_def]
  have h1 : 2 * (d₁ : ℝ) * (B : ℝ) / (A : ℝ) ≤ 2 * (d₂ : ℝ) * (B : ℝ) / (A : ℝ) := by
    gcongr
  have h2 : 0 ≤ ((B : ℝ) / (A : ℝ)) ^ d₁ - 1 := sub_nonneg.mpr (one_le_pow₀ hratio)
  have h3 : ((B : ℝ) / (A : ℝ)) ^ d₁ - 1 ≤ ((B : ℝ) / (A : ℝ)) ^ d₂ - 1 := sub_le_sub_right hpow 1
  exact mul_le_mul h1 h3 h2 (by positivity)

lemma corrDecayFactor_pos {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < corrDecayFactor d α := by
  have h1α : 0 < 1 - α := by linarith
  have hr : 1 < (1 - α) / α := by rw [one_lt_div hα0]; linarith
  have hp : 1 < ((1 - α) / α) ^ d := one_lt_pow₀ hr hd.ne'
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoeff : 0 < 2 * (d : ℝ) * (1 - α) / α := by positivity
  rw [corrDecayFactor_def]
  exact mul_pos hcoeff (sub_pos.mpr hp)

lemma corrDecayFactor_quarter_gt_one {d : ℕ} (hd : 0 < d) :
    1 < corrDecayFactor d (1 / 4) := by
  have h1 : corrDecayFactor 1 (1 / 4) ≤ corrDecayFactor d (1 / 4) :=
    corrDecayFactor_mono_degree hd (by norm_num) (by norm_num)
  have hval : corrDecayFactor 1 (1 / 4) = 12 := by
    rw [corrDecayFactor_def]; norm_num
  linarith

lemma continuousOn_corrDecayFactor (d : ℕ) :
    ContinuousOn (corrDecayFactor d) (Set.Ioc 0 (1 / 2)) := by
  have heq : corrDecayFactor d =
      fun α ↦ (2 * (d : ℝ) * (1 - α) / α) * (((1 - α) / α) ^ d - 1) := by
    ext α; rw [corrDecayFactor_def]
  rw [heq]
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun x hx ↦ hx.1.ne')
    exact continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
  · refine ContinuousOn.sub (ContinuousOn.pow ?_ d) continuousOn_const
    exact ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
      (fun x hx ↦ hx.1.ne')

lemma strictAntiOn_corrDecayFactor {d : ℕ} (hd : 0 < d) :
    StrictAntiOn (corrDecayFactor d) (Set.Ioc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hrx : 1 ≤ (1 - x) / x := by rw [one_le_div hx.1]; linarith [hx.2]
  have hry : 1 ≤ (1 - y) / y := by rw [one_le_div hy.1]; linarith [hy.2]
  have hrlt : (1 - y) / y < (1 - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]
    nlinarith [hx.1, hy.1]
  have hpow : ((1 - y) / y) ^ d < ((1 - x) / x) ^ d :=
    pow_lt_pow_left₀ hrlt (by linarith [hy.2]) hd.ne'
  have hsub_lt : ((1 - y) / y) ^ d - 1 < ((1 - x) / x) ^ d - 1 := sub_lt_sub_right hpow 1
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoeff_lt : 2 * (d : ℝ) * (1 - y) / y < 2 * (d : ℝ) * (1 - x) / x := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hrlt (by positivity)
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hy0 : 0 < y := hy.1
  have hc_pos : 0 < 2 * (d : ℝ) * (1 - y) / y := by positivity
  have hs_pos : 0 < ((1 - x) / x) ^ d - 1 := sub_pos.mpr (lt_of_le_of_lt (one_le_pow₀ hry) hpow)
  rw [corrDecayFactor_def, corrDecayFactor_def]
  calc
    (2 * (d : ℝ) * (1 - y) / y) * (((1 - y) / y) ^ d - 1)
        ≤ (2 * (d : ℝ) * (1 - y) / y) * (((1 - x) / x) ^ d - 1) :=
          mul_le_mul_of_nonneg_left hsub_lt.le hc_pos.le
    _ < (2 * (d : ℝ) * (1 - x) / x) * (((1 - x) / x) ^ d - 1) :=
          mul_lt_mul_of_pos_right hcoeff_lt hs_pos

private lemma exists_alphaThreshold (d : ℕ) (hd : 0 < d) :
    ∃ α ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), corrDecayFactor d α = 1 := by
  have hcont : ContinuousOn (corrDecayFactor d) (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    (continuousOn_corrDecayFactor d).mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hivt := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num) hcont
  have hmem : (1 : ℝ) ∈ Set.Icc (corrDecayFactor d (1 / 2)) (corrDecayFactor d (1 / 4)) := by
    rw [corrDecayFactor_half]
    exact ⟨zero_le_one, (corrDecayFactor_quarter_gt_one hd).le⟩
  obtain ⟨α, hαIcc, hαeq⟩ := hivt hmem
  refine ⟨α, ⟨lt_of_le_of_ne hαIcc.1 ?_, lt_of_le_of_ne hαIcc.2 ?_⟩, hαeq⟩
  · intro h
    have := corrDecayFactor_quarter_gt_one hd
    linarith [h ▸ hαeq]
  · intro h
    have := corrDecayFactor_half d
    linarith [h ▸ hαeq]

/-- The correlation decay threshold $\alpha_\Delta$, equal to the unique root of
`corrDecayFactor Δ α = 1` in `(0, 1/2)` when `Δ ≥ 1`, and `0` when `Δ = 0`. -/
noncomputable def alphaThreshold (Δ : ℕ) : ℝ :=
  if h : 0 < Δ then Classical.choose (exists_alphaThreshold Δ h) else 0

@[simp]
lemma alphaThreshold_zero : alphaThreshold 0 = 0 := by
  simp [alphaThreshold]

lemma alphaThreshold_mem_Ioo {Δ : ℕ} (hΔ : 0 < Δ) :
    alphaThreshold Δ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2) := by
  simp only [alphaThreshold, dite_eq_left_of_eq_true (eq_true hΔ)]
  exact (Classical.choose_spec (exists_alphaThreshold Δ hΔ)).1

lemma alphaThreshold_pos {Δ : ℕ} (hΔ : 0 < Δ) : 0 < alphaThreshold Δ :=
  lt_trans (by norm_num) (alphaThreshold_mem_Ioo hΔ).1

lemma alphaThreshold_lt_half (Δ : ℕ) : alphaThreshold Δ < 1 / 2 := by
  by_cases hΔ : 0 < Δ
  · exact (alphaThreshold_mem_Ioo hΔ).2
  · simp [Nat.eq_zero_of_not_pos hΔ]

lemma corrDecayFactor_alphaThreshold {Δ : ℕ} (hΔ : 0 < Δ) :
    corrDecayFactor Δ (alphaThreshold Δ) = 1 := by
  simp only [alphaThreshold, dite_eq_left_of_eq_true (eq_true hΔ)]
  exact (Classical.choose_spec (exists_alphaThreshold Δ hΔ)).2

/-- Characterization of the contraction regime: for `Δ ≥ 1` and `α ∈ (0, 1/2]`,
`corrDecayFactor Δ α < 1` holds if and only if `alphaThreshold Δ < α`. -/
theorem corrDecayFactor_lt_one_iff {Δ : ℕ} (hΔ : 0 < Δ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    corrDecayFactor Δ α < 1 ↔ alphaThreshold Δ < α := by
  have hT := alphaThreshold_mem_Ioo hΔ
  have hTIoc : alphaThreshold Δ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], hT.2.le⟩
  have hαIoc : α ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hα0, hα1⟩
  have hanti := strictAntiOn_corrDecayFactor hΔ
  rw [← corrDecayFactor_alphaThreshold hΔ]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact lt_irrefl _ hlt
    · exact (hanti hαIoc hTIoc hlt').not_gt hlt
  · intro hlt
    exact hanti hTIoc hαIoc hlt

/-- Any `α > alphaThreshold Δ` with `α ≤ 1/2` gives `corrDecayFactor Δ α < 1` (for all `Δ`). -/
theorem corrDecayFactor_lt_one_of_gt {Δ : ℕ} {α : ℝ}
    (hα : alphaThreshold Δ < α) (hα1 : α ≤ 1 / 2) :
    corrDecayFactor Δ α < 1 := by
  by_cases hΔ : 0 < Δ
  · exact (corrDecayFactor_lt_one_iff hΔ (lt_trans (alphaThreshold_pos hΔ) hα) hα1).mpr hα
  · simp [Nat.eq_zero_of_not_pos hΔ]

end Threshold

/-! ### 3. Discretization, Relaxed Independent Sets, and Marginal Probabilities -/

section Discretization

/-- Discrete upper bound `⌊(1 - α) * N⌋₊` on vertex values in `D_IS(G, α, N)`. -/
noncomputable def allowedUpper (α : ℝ) (N : ℕ) : ℕ :=
  Nat.floor ((1 - α) * (N : ℝ))

lemma allowedUpper_def (α : ℝ) (N : ℕ) :
    allowedUpper α N = Nat.floor ((1 - α) * (N : ℝ)) := by rfl

lemma allowedUpper_le {α : ℝ} (hα : 0 ≤ α) (N : ℕ) : allowedUpper α N ≤ N := by
  rw [allowedUpper_def]
  apply Nat.floor_le_of_le
  nlinarith [Nat.cast_nonneg (α := ℝ) N, hα]

/-- Discrete lower plateau bound `⌊α * N⌋₊`. -/
noncomputable def alphaFloor (α : ℝ) (N : ℕ) : ℕ :=
  Nat.floor (α * (N : ℝ))

lemma alphaFloor_def (α : ℝ) (N : ℕ) : alphaFloor α N = Nat.floor (α * (N : ℝ)) := by rfl

lemma alphaFloor_le_allowedUpper {α : ℝ} (hα : α ≤ 1 / 2) (N : ℕ) :
    alphaFloor α N ≤ allowedUpper α N := by
  rw [alphaFloor_def, allowedUpper_def]
  exact Nat.floor_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

lemma lt_alphaFloor_add_one (α : ℝ) (N : ℕ) :
    α * (N : ℝ) < (alphaFloor α N : ℝ) + 1 := by
  rw [alphaFloor_def]
  exact Nat.lt_floor_add_one _

lemma alphaFloor_add_allowedUpper_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (N : ℕ) :
    alphaFloor α N + allowedUpper α N ≤ N := by
  rw [alphaFloor_def, allowedUpper_def]
  have h1 : (Nat.floor (α * (N : ℝ)) : ℝ) ≤ α * N := Nat.floor_le (by positivity)
  have h2 : (Nat.floor ((1 - α) * (N : ℝ)) : ℝ) ≤ (1 - α) * N :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hα1) (Nat.cast_nonneg N))
  have hsum : (Nat.floor (α * (N : ℝ)) : ℝ) + (Nat.floor ((1 - α) * (N : ℝ)) : ℝ) ≤ N := by
    linarith
  exact_mod_cast hsum

/-- Allowed neighbor assignment range `S_k = [0, min (N - k) M]` as a `Finset ℕ`. -/
def allowedRange (M N k : ℕ) : Finset ℕ :=
  Finset.Icc 0 (min (N - k) M)

lemma allowedRange_def (M N k : ℕ) :
    allowedRange M N k = Finset.Icc 0 (min (N - k) M) := by rfl

@[simp, grind =]
lemma mem_allowedRange_iff {M N k n : ℕ} :
    n ∈ allowedRange M N k ↔ n ≤ M ∧ n ≤ N - k := by
  simp only [allowedRange_def, Finset.mem_Icc, Nat.zero_le, true_and, le_min_iff]
  exact and_comm

lemma mem_allowedRange_iff_add {M N k n : ℕ} (hk : k ≤ N) :
    n ∈ allowedRange M N k ↔ n ≤ M ∧ n + k ≤ N := by
  rw [mem_allowedRange_iff]
  omega

lemma allowedRange_anti {M N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    allowedRange M N k₂ ⊆ allowedRange M N k₁ := by
  intro n hn
  rw [mem_allowedRange_iff] at hn ⊢
  exact ⟨hn.1, by omega⟩

lemma allowedRange_eq_Icc_of_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (N k : ℕ)
    (hk : k ≤ alphaFloor α N) :
    allowedRange (allowedUpper α N) N k = Finset.Icc 0 (allowedUpper α N) := by
  ext n
  simp only [mem_allowedRange_iff, Finset.mem_Icc, Nat.zero_le, true_and]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have := alphaFloor_add_allowedUpper_le hα0 hα1 N
  omega

lemma Icc_alphaFloor_subset_allowedRange {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N k : ℕ)
    (hk : k ≤ allowedUpper α N) :
    Finset.Icc 0 (alphaFloor α N) ⊆ allowedRange (allowedUpper α N) N k := by
  intro n hn
  simp only [Finset.mem_Icc, Nat.zero_le, true_and] at hn
  rw [mem_allowedRange_iff]
  have hsum := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have ha : alphaFloor α N ≤ allowedUpper α N := alphaFloor_le_allowedUpper hα1 N
  exact ⟨by omega, by omega⟩

section GraphCounting

section AssignDefs

variable {V : Type*}

/-- Predicate characterizing relaxed independent sets supported on active vertex set `U`
with coordinate bound `M`, edge sum bound `N`, and partial equality constraints `β`. -/
def IsRelaxedIndepSet (G : SimpleGraph V) (U : Finset V) (M N : ℕ) (β : V → Option ℕ)
    (x : V → ℕ) : Prop :=
  (∀ v ∈ U, x v ≤ M) ∧
  (∀ v ∉ U, x v = 0) ∧
  (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → x u + x v ≤ N) ∧
  (∀ v ∈ U, ∀ c, β v = some c → x v = c)

lemma isRelaxedIndepSet_def (G : SimpleGraph V) (U : Finset V) (M N : ℕ) (β : V → Option ℕ)
    (x : V → ℕ) :
    IsRelaxedIndepSet G U M N β x =
      ((∀ v ∈ U, x v ≤ M) ∧ (∀ v ∉ U, x v = 0) ∧
       (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → x u + x v ≤ N) ∧
       (∀ v ∈ U, ∀ c, β v = some c → x v = c)) := by rfl

instance instDecidableIsRelaxedIndepSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (x : V → ℕ) :
    Decidable (IsRelaxedIndepSet G U M N β x) :=
  decidable_of_iff
    ((∀ v ∈ U, x v ≤ M) ∧ (∀ v : V, v ∉ U → x v = 0) ∧
     (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → x u + x v ≤ N) ∧
     (∀ v ∈ U, (β v).all (fun c ↦ decide (x v = c)) = true))
    (by
      rw [isRelaxedIndepSet_def]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      refine forall₂_congr fun v _ ↦ ?_
      cases β v <;> simp [eq_comm])

/-- Feasibility of partial assignment `β` on active vertex set `U`: assigned values lie in
`[0, M]` and no adjacent constrained pair sums above `N`. -/
def IsFeasibleAssign (G : SimpleGraph V) (U : Finset V) (M N : ℕ) (β : V → Option ℕ) : Prop :=
  (∀ v ∈ U, ∀ c, β v = some c → c ≤ M) ∧
  (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → ∀ c₁ c₂, β u = some c₁ → β v = some c₂ → c₁ + c₂ ≤ N)

lemma isFeasibleAssign_def (G : SimpleGraph V) (U : Finset V) (M N : ℕ) (β : V → Option ℕ) :
    IsFeasibleAssign G U M N β =
      ((∀ v ∈ U, ∀ c, β v = some c → c ≤ M) ∧
       (∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
         ∀ c₁ c₂, β u = some c₁ → β v = some c₂ → c₁ + c₂ ≤ N)) := by rfl

instance instDecidableIsFeasibleAssign (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) : Decidable (IsFeasibleAssign G U M N β) :=
  decidable_of_iff
    ((∀ v ∈ U, (β v).all (fun c ↦ decide (c ≤ M)) = true) ∧
     (∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
       (β u).all (fun c₁ ↦ (β v).all (fun c₂ ↦ decide (c₁ + c₂ ≤ N))) = true))
    (by
      rw [isFeasibleAssign_def]
      refine and_congr ?_ ?_
      · refine forall₂_congr fun v _ ↦ ?_; cases β v <;> simp
      · refine forall₃_congr fun u _ v ↦ forall₂_congr fun _ _ ↦ ?_
        cases β u <;> cases β v <;> simp)

lemma isFeasibleAssign_erase [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {M N : ℕ}
    {β : V → Option ℕ} (v : V) (hβ : IsFeasibleAssign G U M N β) :
    IsFeasibleAssign G (U.erase v) M N β :=
  ⟨fun u hu ↦ hβ.1 u (Finset.mem_of_mem_erase hu),
   fun u hu w hw hadj ↦ hβ.2 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hadj⟩

lemma isFeasibleAssign_update_zero [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {M N : ℕ}
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) (v : V) (hMN : M ≤ N) :
    IsFeasibleAssign G U M N (Function.update β v (some 0)) := by
  refine ⟨fun u hu c hc ↦ ?_, fun u hu w hw hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp only [Function.update_self, Option.some.injEq] at hc; omega
    · rw [Function.update_of_ne huv] at hc; exact hβ.1 u hu c hc
  · by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.some.injEq] at hc₁
      have hne : w ≠ u := (G.ne_of_adj hadj).symm
      rw [Function.update_of_ne hne] at hc₂
      have hc2M := hβ.1 w hw c₂ hc₂
      omega
    · rw [Function.update_of_ne huv] at hc₁
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, Option.some.injEq] at hc₂
        have hc1M := hβ.1 u hu c₁ hc₁
        omega
      · rw [Function.update_of_ne hwv] at hc₂
        exact hβ.2 u hu w hw hadj c₁ c₂ hc₁ hc₂

lemma isFeasibleAssign_update_le_alpha [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ} {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) (v : V) {n : ℕ}
    (hn : n ≤ alphaFloor α N) :
    IsFeasibleAssign G U (allowedUpper α N) N (Function.update β v (some n)) := by
  have hsum := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have hnM : n ≤ allowedUpper α N := hn.trans (alphaFloor_le_allowedUpper hα1 N)
  refine ⟨fun u hu c hc ↦ ?_, fun u hu w hw hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simp only [Function.update_self, Option.some.injEq] at hc; omega
    · rw [Function.update_of_ne huv] at hc; exact hβ.1 u hu c hc
  · by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.some.injEq] at hc₁
      rw [Function.update_of_ne (G.ne_of_adj hadj).symm] at hc₂
      have := hβ.1 w hw c₂ hc₂
      omega
    · rw [Function.update_of_ne huv] at hc₁
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, Option.some.injEq] at hc₂
        have := hβ.1 u hu c₁ hc₁
        omega
      · rw [Function.update_of_ne hwv] at hc₂
        exact hβ.2 u hu w hw hadj c₁ c₂ hc₁ hc₂

/-- The maximum constrained value among neighbors of `v` in `U` (0 if none are constrained). -/
def maxNeighborConstraint (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (β : V → Option ℕ) (v : V) : ℕ :=
  (U.filter (G.Adj v)).sup fun u ↦ (β u).getD 0

lemma maxNeighborConstraint_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (β : V → Option ℕ) (v : V) :
    maxNeighborConstraint G U β v = (U.filter (G.Adj v)).sup fun u ↦ (β u).getD 0 := by rfl

lemma maxNeighborConstraint_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) (v : V) :
    maxNeighborConstraint G U β v ≤ M := by
  rw [maxNeighborConstraint_def]
  refine Finset.sup_le fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  cases h : β u with
  | none => simp
  | some c => exact hβ.1 u hu.1 c h

lemma le_maxNeighborConstraint {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {β : V → Option ℕ} {v u : V} (hu : u ∈ U) (hadj : G.Adj v u)
    {c : ℕ} (hc : β u = some c) :
    c ≤ maxNeighborConstraint G U β v := by
  rw [maxNeighborConstraint_def]
  have hmem : u ∈ U.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hu, hadj⟩
  have hsup : (β u).getD 0 ≤ (U.filter (G.Adj v)).sup fun w ↦ (β w).getD 0 :=
    Finset.le_sup (f := fun w ↦ (β w).getD 0) hmem
  simpa [hc] using hsup

lemma isFeasibleAssign_update_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hMN : M ≤ N)
    (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) {n : ℕ} :
    IsFeasibleAssign G U M N (Function.update β v (some n)) ↔
      n ≤ M ∧ n + maxNeighborConstraint G U β v ≤ N := by
  constructor
  · intro h
    have hnM : n ≤ M := h.1 v hv n (by simp)
    refine ⟨hnM, ?_⟩
    rw [maxNeighborConstraint_def]
    by_cases hne : (U.filter (G.Adj v)).Nonempty
    · have hle : ∀ u ∈ U.filter (G.Adj v), (β u).getD 0 ≤ N - n := by
        intro u hu
        rw [Finset.mem_filter] at hu
        cases hbu : β u with
        | none => simp
        | some c =>
          have hne_uv : u ≠ v := (G.ne_of_adj hu.2).symm
          have hsum := h.2 v hv u hu.1 hu.2 n c (by simp) (by simp [hne_uv, hbu])
          simp only [Option.getD_some]
          omega
      have hsup : (U.filter (G.Adj v)).sup (fun u ↦ (β u).getD 0) ≤ N - n := Finset.sup_le hle
      omega
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
      omega
  · intro ⟨hnM, hnb⟩
    refine ⟨fun u hu c hc ↦ ?_, fun u hu w hw hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    · by_cases huv : u = v
      · subst huv; simp only [Function.update_self, Option.some.injEq] at hc; exact hc ▸ hnM
      · rw [Function.update_of_ne huv] at hc; exact hβ.1 u hu c hc
    · by_cases huv : u = v
      · subst huv
        simp only [Function.update_self, Option.some.injEq] at hc₁
        have hne : w ≠ u := (G.ne_of_adj hadj).symm
        rw [Function.update_of_ne hne] at hc₂
        have hc₂le := le_maxNeighborConstraint hw hadj hc₂
        omega
      · rw [Function.update_of_ne huv] at hc₁
        by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self, Option.some.injEq] at hc₂
          have hc₁le := le_maxNeighborConstraint hu hadj.symm hc₁
          omega
        · rw [Function.update_of_ne hwv] at hc₂
          exact hβ.2 u hu w hw hadj c₁ c₂ hc₁ hc₂

private def embedBoundedFn [DecidableEq V] (U : Finset V) (M : ℕ)
    (f : V → Fin (M + 1)) : V → ℕ :=
  fun v ↦ if v ∈ U then (f v).1 else 0

private lemma embedBoundedFn_injective [DecidableEq V] (U : Finset V) (M : ℕ) :
    ∀ x : V → ℕ, (∀ v ∈ U, x v ≤ M) → (∀ v ∉ U, x v = 0) →
      ∃ f : V → Fin (M + 1), embedBoundedFn U M f = x := by
  intro x hxM hx0
  refine ⟨fun v ↦ if hv : v ∈ U then ⟨x v, Nat.lt_succ_of_le (hxM v hv)⟩ else 0, ?_⟩
  ext v
  simp only [embedBoundedFn]
  split_ifs with hv
  · rfl
  · exact (hx0 v hv).symm

end AssignDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of restricted relaxed independent sets
$\mathcal{D}_{\mathrm{IS}}(G[U], M, N, \beta)$. -/
def relaxedIndepSetFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) : Finset (V → ℕ) :=
  (Finset.univ.image (embedBoundedFn U M)).filter (IsRelaxedIndepSet G U M N β)

@[simp, grind =]
lemma mem_relaxedIndepSetFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} {x : V → ℕ} :
    x ∈ relaxedIndepSetFinset G U M N β ↔ IsRelaxedIndepSet G U M N β x := by
  simp only [relaxedIndepSetFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  intro hx
  exact embedBoundedFn_injective U M x hx.1 hx.2.1

/-- The partition function $Z(G[U], \beta) = |\mathcal{D}_{\mathrm{IS}}(G[U], M, N, \beta)|$. -/
def partitionFn (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) : ℕ :=
  (relaxedIndepSetFinset G U M N β).card

lemma partitionFn_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) :
    partitionFn G U M N β = (relaxedIndepSetFinset G U M N β).card := by rfl

private def zeroExtendAssign (U : Finset V) (β : V → Option ℕ) : V → ℕ :=
  fun v ↦ if v ∈ U then (β v).getD 0 else 0

/-- Characterization of feasibility: `IsFeasibleAssign G U M N β` holds if and only if
`partitionFn G U M N β > 0` (when `M ≤ N`). -/
theorem isFeasibleAssign_iff_partitionFn_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hMN : M ≤ N) :
    IsFeasibleAssign G U M N β ↔ 0 < partitionFn G U M N β := by
  rw [partitionFn_def, Finset.card_pos]
  constructor
  · intro hβ
    refine ⟨zeroExtendAssign U β, mem_relaxedIndepSetFinset_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro v hv
      simp only [zeroExtendAssign, hv, ↓reduceIte]
      cases h : β v with
      | none => simp
      | some c => exact hβ.1 v hv c h
    · intro v hv
      simp [zeroExtendAssign, hv]
    · intro u hu w hw hadj
      simp only [zeroExtendAssign, hu, hw, ↓reduceIte]
      cases h1 : β u with
      | none =>
        cases h2 : β w with
        | none => simp
        | some c₂ => have := hβ.1 w hw c₂ h2; simp; omega
      | some c₁ =>
        cases h2 : β w with
        | none => have := hβ.1 u hu c₁ h1; simp; omega
        | some c₂ => exact hβ.2 u hu w hw hadj c₁ c₂ h1 h2
    · intro v hv c hc
      simp [zeroExtendAssign, hv, hc]
  · rintro ⟨x, hx⟩
    rw [mem_relaxedIndepSetFinset_iff] at hx
    refine ⟨fun v hv c hc ↦ ?_, fun u hu w hw hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    · rw [← hx.2.2.2 v hv c hc]; exact hx.1 v hv
    · rw [← hx.2.2.2 u hu c₁ hc₁, ← hx.2.2.2 w hw c₂ hc₂]; exact hx.2.2.1 u hu w hw hadj

lemma partitionFn_eq_zero_of_not_feasible {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hMN : M ≤ N)
    (hnot : ¬ IsFeasibleAssign G U M N β) :
    partitionFn G U M N β = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ hnot ((isFeasibleAssign_iff_partitionFn_pos hMN).mpr h)

/-- The marginal probability $x(G[U], v \leftarrow n, \beta) = Z(G[U], (\beta, v \leftarrow n)) /
Z(G[U], \beta)$, defined to be `0` when $Z(G[U], \beta) = 0$. -/
noncomputable def marginalProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (v : V) (n : ℕ) : ℝ :=
  if partitionFn G U M N β = 0 then 0
  else (partitionFn G U M N (Function.update β v (some n)) : ℝ) / (partitionFn G U M N β : ℝ)

lemma marginalProb_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (v : V) (n : ℕ) :
    marginalProb G U M N β v n =
      if partitionFn G U M N β = 0 then 0
      else (partitionFn G U M N (Function.update β v (some n)) : ℝ) /
        (partitionFn G U M N β : ℝ) := by rfl

lemma marginalProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (M N : ℕ) (β : V → Option ℕ) (v : V) (n : ℕ) :
    0 ≤ marginalProb G U M N β v n := by
  rw [marginalProb_def]
  split_ifs <;> positivity

lemma marginalProb_eq_zero_of_not_feasible {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hMN : M ≤ N)
    (hnot : ¬ IsFeasibleAssign G U M N β) (v : V) (n : ℕ) :
    marginalProb G U M N β v n = 0 := by
  simp [marginalProb_def, partitionFn_eq_zero_of_not_feasible hMN hnot]

lemma marginalProb_eq_zero_of_gt {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (v : V) (hv : v ∈ U) {n : ℕ} (hn : M < n) :
    marginalProb G U M N β v n = 0 := by
  rw [marginalProb_def]
  split_ifs with hZ
  · rfl
  · have h0 : partitionFn G U M N (Function.update β v (some n)) = 0 := by
      rw [partitionFn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_relaxedIndepSetFinset_iff] at hx
      have hle := hx.1 v hv
      have heq := hx.2.2.2 v hv n (by simp)
      omega
    simp [h0]

lemma sum_marginalProb_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {M N : ℕ} {β : V → Option ℕ} (hpos : 0 < partitionFn G U M N β)
    {v : V} (hv : v ∈ U) (hvn : β v = none) :
    ∑ n ∈ Finset.Icc 0 M, marginalProb G U M N β v n = 1 := by
  have hZne : partitionFn G U M N β ≠ 0 := hpos.ne'
  simp only [marginalProb_def, hZne, ↓reduceIte, ← Finset.sum_div]
  rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hZne)]
  norm_cast
  have hbi : relaxedIndepSetFinset G U M N β =
      (Finset.Icc 0 M).biUnion fun n ↦
        relaxedIndepSetFinset G U M N (Function.update β v (some n)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and,
      mem_relaxedIndepSetFinset_iff]
    constructor
    · intro hx
      refine ⟨x v, hx.1 v hv, hx.1, hx.2.1, hx.2.2.1, fun w hw c hc ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp only [Function.update_self, Option.some.injEq] at hc; exact hc
      · rw [Function.update_of_ne hwv] at hc; exact hx.2.2.2 w hw c hc
    · rintro ⟨n, _, hx⟩
      refine ⟨hx.1, hx.2.1, hx.2.2.1, fun w hw c hc ↦ ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp [hvn] at hc
      · exact hx.2.2.2 w hw c (by simpa [Function.update_of_ne hwv] using hc)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 M : Set ℕ)
      fun n ↦ relaxedIndepSetFinset G U M N (Function.update β v (some n)) := by
    intro n₁ _ n₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    rw [mem_relaxedIndepSetFinset_iff] at hx1 hx2
    have e1 := hx1.2.2.2 v hv n₁ (by simp)
    have e2 := hx2.2.2.2 v hv n₂ (by simp)
    exact hne (e1.symm.trans e2)
  rw [partitionFn_def, hbi, Finset.card_biUnion hdisj]
  rfl

end GraphCounting

end Discretization

end Papers.arxiv_2312_03906
