module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Core Definitions, Conditions, and Section 1 Remarks

Foundational definitions and Section 1 remarks for generalized Orlicz De Giorgi classes
`DG^-(Ω)`: `IsGenOrliczGrowth` (`(Φ)`), `MemW1Phi` / `IsDeGiorgiMinus` / `InDeGiorgiMinus`
(`W^{1,Φ(·)}(Ω)` and `DG^-_Φ(Ω)`), `HasPhiLambda` / `IsPhiLambdaStrict` / `HasLambdaDecay`
(`(Φ_λ)` and `(λ)`), and Remarks 1.1–1.2 (`rem1_1_*`, `rem1_2_*`).
Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology

/-! ## Section 1: Generalized Orlicz Growth Condition `(Φ)` -/

/-- Generalized Orlicz growth `(Φ)` and standing properties on an open domain `Ω ⊆ ℝ^n`. -/
structure IsGenOrliczGrowth {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p q : ℝ) : Prop where
  hp : 1 < p
  hpq : p < q
  meas : ∀ v : ℝ, 0 ≤ v → AEStronglyMeasurable (fun x => Φ x v) (volume.restrict (Ω : Set _))
  nonneg : ∀ x ∈ (Ω : Set _), ∀ v, 0 ≤ v → 0 ≤ Φ x v
  zero_eq : ∀ x ∈ (Ω : Set _), Φ x 0 = 0
  pos_of_pos : ∀ x ∈ (Ω : Set _), ∀ v, 0 < v → 0 < Φ x v
  mono : ∀ x ∈ (Ω : Set _), MonotoneOn (Φ x) (Set.Ici 0)
  growth : ∀ x ∈ (Ω : Set _), ∀ v w, 0 < v → v ≤ w →
    (w / v) ^ p ≤ Φ x w / Φ x v ∧ Φ x w / Φ x v ≤ (w / v) ^ q

namespace IsGenOrliczGrowth
variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ}

lemma hp_pos (h : IsGenOrliczGrowth Φ Ω p q) : 0 < p := zero_lt_one.trans h.hp
lemma hq_pos (h : IsGenOrliczGrowth Φ Ω p q) : 0 < q := h.hp_pos.trans h.hpq
lemma one_lt_q (h : IsGenOrliczGrowth Φ Ω p q) : 1 < q := h.hp.trans h.hpq
lemma hp_le_q (h : IsGenOrliczGrowth Φ Ω p q) : p ≤ q := h.hpq.le

/-- Raising the upper growth exponent `q` preserves `IsGenOrliczGrowth`. -/
theorem mono_q (h : IsGenOrliczGrowth Φ Ω p q) {q' : ℝ} (hq : q ≤ q') :
    IsGenOrliczGrowth Φ Ω p q' where
  hp := h.hp; hpq := h.hpq.trans_le hq; meas := h.meas; nonneg := h.nonneg
  zero_eq := h.zero_eq; pos_of_pos := h.pos_of_pos; mono := h.mono
  growth x hx v w hv hvw := let g := h.growth x hx v w hv hvw
    ⟨g.1, g.2.trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 hvw) hq)⟩

lemma mul_le_growth (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {v w : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) : (w / v) ^ p * Φ x v ≤ Φ x w :=
  (le_div_iff₀ (h.pos_of_pos x hx v hv)).mp (h.growth x hx v w hv hvw).1

lemma growth_le_mul (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {v w : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) : Φ x w ≤ (w / v) ^ q * Φ x v :=
  (div_le_iff₀ (h.pos_of_pos x hx v hv)).mp (h.growth x hx v w hv hvw).2

lemma growth_mul_le (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {t v : ℝ}
    (ht : 1 ≤ t) (hv : 0 ≤ v) : t ^ p * Φ x v ≤ Φ x (t * v) ∧ Φ x (t * v) ≤ t ^ q * Φ x v := by
  rcases eq_or_lt_of_le hv with rfl | hvp; · simp [h.zero_eq x hx]
  have hg := h.growth x hx v (t * v) hvp (le_mul_of_one_le_left hv ht)
  rw [mul_div_cancel_right₀ t hvp.ne'] at hg
  exact ⟨(le_div_iff₀ (h.pos_of_pos x hx v hvp)).mp hg.1,
    (div_le_iff₀ (h.pos_of_pos x hx v hvp)).mp hg.2⟩

lemma growth_le_mul_of_le_one (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {t v : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv : 0 ≤ v) :
    t ^ q * Φ x v ≤ Φ x (t * v) ∧ Φ x (t * v) ≤ t ^ p * Φ x v := by
  rcases eq_or_lt_of_le ht0 with rfl | htp; · simp [h.zero_eq x hx, h.hq_pos.ne', h.hp_pos.ne']
  have hg := h.growth_mul_le hx ((one_le_inv₀ htp).mpr ht1) (mul_nonneg ht0 hv)
  rw [show t⁻¹ * (t * v) = v by field_simp [htp.ne'], Real.inv_rpow ht0, Real.inv_rpow ht0] at hg
  exact ⟨(le_inv_mul_iff₀ (Real.rpow_pos_of_pos htp q)).mp hg.2,
    (inv_mul_le_iff₀ (Real.rpow_pos_of_pos htp p)).mp hg.1⟩

/-- Orlicz Young's inequality: `a^(-p) * Φ(x, a) * b^p ≤ Φ(x, a) + Φ(x, b)`. -/
theorem young_orlicz (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) : a ^ (-p) * Φ x a * b ^ p ≤ Φ x a + Φ x b := by
  have hΦa := h.nonneg x hx a ha.le; have hΦb := h.nonneg x hx b hb
  rcases le_total b a with hba | hab
  · exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba h.hp_pos.le) (mul_nonneg
      (Real.rpow_nonneg ha.le _) hΦa)).trans_eq (by rw [mul_assoc, mul_comm (Φ x a), ← mul_assoc,
        ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul])).trans
      (le_add_of_nonneg_right hΦb)
  exact (le_of_eq (by rw [Real.div_rpow hb ha.le, div_eq_mul_inv, Real.rpow_neg ha.le]; ring)
    ).trans ((h.mul_le_growth hx ha hab).trans (le_add_of_nonneg_left hΦa))

lemma continuousWithinAt_zero (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) :
    ContinuousWithinAt (Φ x) (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, h.zero_eq x hx, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hΦ1 := h.pos_of_pos x hx 1 zero_lt_one
  refine ⟨min 1 ((ε / (2 * Φ x 1)) ^ (1 / p)), lt_min zero_lt_one (by positivity),
    fun {v} (hv : 0 ≤ v) hd => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hv] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg x hx _ hv)]
  have hvp : v ^ p < ε / (2 * Φ x 1) := (Real.rpow_lt_rpow hv (hd.trans_le (min_le_right _ _))
    h.hp_pos).trans_eq (by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h.hp_pos.ne', Real.rpow_one])
  have hsc : Φ x v ≤ v ^ p * Φ x 1 := by
    simpa using (h.growth_le_mul_of_le_one hx hv (hd.trans_le (min_le_left _ _)).le zero_le_one).2
  exact (hsc.trans_lt ((mul_lt_mul_of_pos_right hvp hΦ1).trans_eq (by field_simp [hΦ1.ne']))).trans
    (half_lt_self hε)

lemma continuousAt_of_pos (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) {v₀ : ℝ}
    (hv₀ : 0 < v₀) : ContinuousAt (Φ x) v₀ := by
  have hlim (r : ℝ) : Filter.Tendsto (fun v => (v / v₀) ^ r * Φ x v₀) (𝓝 v₀) (𝓝 (Φ x v₀)) := by
    have ht : ContinuousAt (fun v => (v / v₀) ^ r * Φ x v₀) v₀ :=
      ((continuousAt_id.div continuousAt_const hv₀.ne').rpow_const
        (Or.inl (div_pos hv₀ hv₀).ne')).mul continuousAt_const
    simpa [div_self hv₀.ne'] using ht.tendsto
  have hbd : ∀ᶠ v in 𝓝 v₀, min ((v / v₀) ^ p * Φ x v₀) ((v / v₀) ^ q * Φ x v₀) ≤ Φ x v ∧
      Φ x v ≤ max ((v / v₀) ^ p * Φ x v₀) ((v / v₀) ^ q * Φ x v₀) := by
    filter_upwards [Ioi_mem_nhds hv₀] with v (hv : 0 < v)
    rcases le_total v₀ v with hvv₀ | hvv₀
    · exact ⟨min_le_of_left_le (h.mul_le_growth hx hv₀ hvv₀),
        le_max_of_le_right (h.growth_le_mul hx hv₀ hvv₀)⟩
    · have hg := h.growth_le_mul_of_le_one hx (div_pos hv hv₀).le ((div_le_one hv₀).2 hvv₀) hv₀.le
      rw [div_mul_cancel₀ _ hv₀.ne'] at hg; exact ⟨min_le_of_right_le hg.1, le_max_of_le_left hg.2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hlim p).min (hlim q))
    (by simpa using (hlim p).max (hlim q)) (hbd.mono fun _ h => h.1)
    (hbd.mono fun _ h => h.2)

/-- Continuity of `v ↦ Φ(x, v)` on `[0, ∞)` for every `x ∈ Ω`. -/
theorem continuousOn_Ici (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) :
    ContinuousOn (Φ x) (Set.Ici 0) := fun v hv => (eq_or_lt_of_le (hv : 0 ≤ v)).elim
  (fun e => e ▸ h.continuousWithinAt_zero hx)
  fun hp => (h.continuousAt_of_pos hx hp).continuousWithinAt

lemma tendsto_nhdsWithin_zero (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) :
    Filter.Tendsto (Φ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [ContinuousWithinAt, h.zero_eq x hx] using
    (h.continuousWithinAt_zero hx).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

lemma tendsto_atTop (h : IsGenOrliczGrowth Φ Ω p q) {x} (hx : x ∈ (Ω : Set _)) :
    Filter.Tendsto (Φ x) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun _ hv =>
    by simpa [div_one] using h.mul_le_growth hx zero_lt_one hv)
    ((tendsto_rpow_atTop h.hp_pos).atTop_mul_const (h.pos_of_pos x hx 1 zero_lt_one))

/-- Carathéodory measurability on `Ω` for any nonnegative `AEStronglyMeasurable` function `g`. -/
theorem aestronglyMeasurable_comp (h : IsGenOrliczGrowth Φ Ω p q) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set _)))
    (hg0 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), 0 ≤ g x) :
    AEStronglyMeasurable (fun x => Φ x (g x)) (volume.restrict (Ω : Set _)) := by
  let g' (x) := max (hg.mk g x) 0; have hg'_nn (x) : 0 ≤ g' x := le_max_right _ _
  have hg'_m : Measurable g' := hg.stronglyMeasurable_mk.measurable.max measurable_const
  refine AEStronglyMeasurable.congr (f := fun x => Φ x (g' x)) ?_ (by
    filter_upwards [hg.ae_eq_mk, hg0] with x hm hx
    exact congrArg (Φ x) (hm.trans (max_eq_left (hm ▸ hx)).symm).symm)
  let s (k : ℕ) (x) := (Nat.floor ((2 : ℝ) ^ k * g' x) : ℝ) / (2 : ℝ) ^ k
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := fun k x => Φ x (s k x)) (fun k =>
    let A (m : ℕ) := (fun x => (2 : ℝ) ^ k * g' x) ⁻¹' Set.Ico (m : ℝ) ((m : ℝ) + 1)
    have hmem (x m) : x ∈ A m ↔ Nat.floor ((2 : ℝ) ^ k * g' x) = m :=
      (Nat.floor_eq_iff (mul_nonneg (pow_nonneg zero_le_two k) (hg'_nn x))).symm
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (f := fun M x => ∑ m ∈ Finset.range M,
      (A m).indicator (fun y => Φ y ((m : ℝ) / (2 : ℝ) ^ k)) x) (fun M =>
      Finset.aestronglyMeasurable_fun_sum _ fun m _ => (h.meas ((m : ℝ) / (2 : ℝ) ^ k)
        (by positivity)).indicator (measurableSet_Ico.preimage (measurable_const.mul hg'_m)))
      (Filter.Eventually.of_forall fun x => tendsto_atTop_of_eventually_const
        (i₀ := Nat.floor ((2 : ℝ) ^ k * g' x) + 1) fun M hM => by
        rw [Finset.sum_eq_single (Nat.floor ((2 : ℝ) ^ k * g' x))]
        · simp [Set.indicator_of_mem ((hmem x _).mpr rfl), s]
        · exact fun m _ hm => Set.indicator_of_notMem (by rw [hmem]; exact fun e => hm e.symm) _
        · exact fun hn => absurd (Finset.mem_range.mpr (Nat.lt_of_succ_le hM)) hn)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
  have h2 : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)
  have h2p (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity
  exact (h.continuousOn_Ici hxΩ (g' x) (hg'_nn x)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := g' x)).sub h2)
        tendsto_const_nhds
        (fun k => (le_div_iff₀ (h2p k)).mpr (by
          rw [sub_mul, inv_mul_cancel₀ (h2p k).ne']
          linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * g' x)]))
        (fun k => (div_le_iff₀ (h2p k)).mpr
          (by linarith [Nat.floor_le (mul_nonneg (pow_nonneg zero_le_two k) (hg'_nn x))])))
      (Filter.Eventually.of_forall fun k => div_nonneg (Nat.cast_nonneg _) (h2p k).le))

lemma aestronglyMeasurable_comp_on (h : IsGenOrliczGrowth Φ Ω p q)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ (Ω : Set _)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set _)))
    (hg0 : ∀ᵐ x ∂(volume.restrict (Ω : Set _)), 0 ≤ g x) :
    AEStronglyMeasurable (fun x => Φ x (g x)) (volume.restrict S) :=
  (h.aestronglyMeasurable_comp hg hg0).mono_measure (Measure.restrict_mono hS le_rfl)
end IsGenOrliczGrowth

/-! ## Section 2: Generalized Orlicz-Sobolev Space and De Giorgi Class `DG^-(Ω)` -/

section DeGiorgiClass
variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- Membership in `W^{1, Φ(·)}(Ω)`: `u ∈ W^{1,1}(Ω)` with `∫_Ω Φ(x, |∇u|) dx < ∞`. -/
def MemW1Phi (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume Ω 1) : Prop :=
  IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖) (Ω : Set (EuclideanSpace ℝ (Fin n))) volume
theorem memW1Phi_def : @MemW1Phi n = fun Φ (Ω : Opens (EuclideanSpace ℝ (Fin n))) u =>
    IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖) (Ω : Set _) volume := by rfl
@[simp] theorem memW1Phi_iff (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 1) : MemW1Phi Φ Ω u ↔
    IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖) (Ω : Set _) volume := by exact Iff.rfl

/-- The elliptic De Giorgi class `DG^-_Φ(Ω)` with constant `c > 0` and exponent `q > 1`. -/
def IsDeGiorgiMinus (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (c q : ℝ) (u : W1p volume Ω 1) : Prop :=
  MemW1Phi Φ Ω u ∧ 0 < c ∧ 1 < q ∧ ∀ x₀ (r : ℝ), 0 < r → ball x₀ (8 * r) ⊆ (Ω : Set _) →
    ∀ k σ : ℝ, σ ∈ Set.Ioo 0 1 →
      ∫ x in ball x₀ (r * (1 - σ)) ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ≤
      (c / σ ^ q) * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
        Φ x (max (k - W1p.value u x) 0 / r)
theorem isDeGiorgiMinus_def : @IsDeGiorgiMinus n = fun Φ Ω c q u =>
    MemW1Phi Φ Ω u ∧ 0 < c ∧ 1 < q ∧ ∀ x₀ (r : ℝ), 0 < r → ball x₀ (8 * r) ⊆ (Ω : Set _) →
      ∀ k σ : ℝ, σ ∈ Set.Ioo 0 1 →
        ∫ x in ball x₀ (r * (1 - σ)) ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ≤
        (c / σ ^ q) * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
          Φ x (max (k - W1p.value u x) 0 / r) := by rfl
@[simp] theorem isDeGiorgiMinus_iff (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (c q : ℝ) (u : W1p volume Ω 1) :
    IsDeGiorgiMinus Φ Ω c q u ↔ IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖) (Ω : Set _)
      volume ∧ 0 < c ∧ 1 < q ∧ ∀ x₀ (r : ℝ), 0 < r → ball x₀ (8 * r) ⊆ (Ω : Set _) →
      ∀ k σ : ℝ, σ ∈ Set.Ioo 0 1 →
        ∫ x in ball x₀ (r * (1 - σ)) ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ≤
        (c / σ ^ q) * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
          Φ x (max (k - W1p.value u x) 0 / r) := by simp only [isDeGiorgiMinus_def, memW1Phi_iff]

private lemma integral_phi_nonneg (hnn : ∀ x ∈ (Ω : Set _), ∀ v, 0 ≤ v → 0 ≤ Φ x v)
    (u : W1p volume Ω 1) {x₀} {r : ℝ} (hr : 0 < r) (hb : ball x₀ (8 * r) ⊆ (Ω : Set _))
    (k : ℝ) :
    0 ≤ ∫ x in ball x₀ r ∩ {x | W1p.value u x < k}, Φ x (max (k - W1p.value u x) 0 / r) :=
  integral_nonneg_of_ae (Filter.Eventually.mono (ae_mono (Measure.restrict_mono
    (Set.inter_subset_left.trans ((ball_subset_ball (by linarith)).trans hb)) le_rfl)
    (ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet)) fun x hxΩ =>
      hnn x hxΩ _ (div_nonneg (le_max_right _ _) hr.le))

namespace IsDeGiorgiMinus
variable {c q : ℝ} {u : W1p volume Ω 1}
lemma memW1Phi (h : IsDeGiorgiMinus Φ Ω c q u) : MemW1Phi Φ Ω u := h.1
lemma hc (h : IsDeGiorgiMinus Φ Ω c q u) : 0 < c := h.2.1
lemma one_lt_q (h : IsDeGiorgiMinus Φ Ω c q u) : 1 < q := h.2.2.1
lemma energy_le (h : IsDeGiorgiMinus Φ Ω c q u) {x₀} {r : ℝ} (hr : 0 < r)
    (hb : ball x₀ (8 * r) ⊆ (Ω : Set _)) (k : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 1) :
    ∫ x in ball x₀ (r * (1 - σ)) ∩ {x | W1p.value u x < k}, Φ x ‖W1p.gradient u x‖ ≤
    (c / σ ^ q) * ∫ x in ball x₀ r ∩ {x | W1p.value u x < k},
      Φ x (max (k - W1p.value u x) 0 / r) := h.2.2.2 x₀ r hr hb k σ hσ

/-- Monotonicity of `IsDeGiorgiMinus` in `q` assuming nonnegativity of `Φ`. -/
theorem mono_q_of_nonneg (h : IsDeGiorgiMinus Φ Ω c q u)
    (hnn : ∀ x ∈ (Ω : Set _), ∀ v, 0 ≤ v → 0 ≤ Φ x v) {q' : ℝ} (hq : q ≤ q') :
    IsDeGiorgiMinus Φ Ω c q' u :=
  ⟨h.memW1Phi, h.hc, h.one_lt_q.trans_le hq, fun _ _ hr hb k _ hσ => (h.energy_le hr hb k
    hσ).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.hc.le
      (Real.rpow_pos_of_pos hσ.1 q') (Real.rpow_le_rpow_of_exponent_ge hσ.1 hσ.2.le hq))
      (integral_phi_nonneg hnn u hr hb k))⟩

/-- Monotonicity of `IsDeGiorgiMinus` in `q` under `IsGenOrliczGrowth`. -/
theorem mono_q (h : IsDeGiorgiMinus Φ Ω c q u) {p₀ q₀ : ℝ} (hΦ : IsGenOrliczGrowth Φ Ω p₀ q₀)
    {q' : ℝ} (hq : q ≤ q') : IsDeGiorgiMinus Φ Ω c q' u := h.mono_q_of_nonneg hΦ.nonneg hq
end IsDeGiorgiMinus

/-- Existential membership in `DG^-_Φ(Ω)`. -/
def InDeGiorgiMinus (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p volume Ω 1) : Prop := ∃ c q, IsDeGiorgiMinus Φ Ω c q u
theorem inDeGiorgiMinus_def : @InDeGiorgiMinus n = fun Φ Ω u => ∃ c q, IsDeGiorgiMinus Φ Ω c q u :=
  by rfl
@[simp] theorem inDeGiorgiMinus_iff (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u : W1p volume Ω 1) :
    InDeGiorgiMinus Φ Ω u ↔ ∃ c q, IsDeGiorgiMinus Φ Ω c q u := by exact Iff.rfl

/-- Non-vacuity witness: `0 ∈ DG^-_Φ(Ω)` for every `Ω` under `(Φ)`. -/
theorem IsGenOrliczGrowth.zero_isDeGiorgiMinus {p q : ℝ} (hΦ : IsGenOrliczGrowth Φ Ω p q) :
    IsDeGiorgiMinus Φ Ω 1 q (0 : W1p volume Ω 1) := by
  have hgrad : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      Φ x ‖W1p.gradient (0 : W1p volume Ω 1) x‖ = 0 := by
    have h0 : ⇑(W1p.gradient (0 : W1p volume Ω 1)) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [← W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 1 _
    filter_upwards [h0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx0 hxΩ
    rw [hx0, Pi.zero_apply, norm_zero, hΦ.zero_eq x hxΩ]
  refine (isDeGiorgiMinus_iff _ _ _ _ _).mpr ⟨(integrable_zero _ ℝ _).congr
    (hgrad.mono fun _ hx => hx.symm), zero_lt_one, hΦ.one_lt_q, fun x₀ r hr hb k σ hσ => ?_⟩
  rw [integral_eq_zero_of_ae (ae_mono (Measure.restrict_mono (Set.inter_subset_left.trans
    ((ball_subset_ball (by nlinarith [hσ.1, hr])).trans hb)) le_rfl) hgrad)]
  exact mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hσ.1.le q))
    (integral_phi_nonneg hΦ.nonneg 0 hr hb k)
end DeGiorgiClass

/-! ## Section 3: Conditions `(Φ_λ)` and `(λ)` -/

section PhiLambda
section SupInf
variable {E₀ : Type*}

/-- Pointwise supremum `Φ^+_S(v) := sup_{x ∈ S} Φ(x, v)`. -/
noncomputable def phiSup (Φ : E₀ → ℝ → ℝ) (S : Set E₀) (v : ℝ) : ℝ := sSup ((fun x => Φ x v) '' S)
/-- Pointwise infimum `Φ^-_S(v) := inf_{x ∈ S} Φ(x, v)`. -/
noncomputable def phiInf (Φ : E₀ → ℝ → ℝ) (S : Set E₀) (v : ℝ) : ℝ := sInf ((fun x => Φ x v) '' S)
theorem phiSup_def : @phiSup E₀ = fun Φ S v => sSup ((fun x => Φ x v) '' S) := by rfl
@[simp] theorem phiSup_apply (Φ : E₀ → ℝ → ℝ) (S : Set E₀) (v : ℝ) :
    phiSup Φ S v = sSup ((fun x => Φ x v) '' S) := by rfl
theorem phiInf_def : @phiInf E₀ = fun Φ S v => sInf ((fun x => Φ x v) '' S) := by rfl
@[simp] theorem phiInf_apply (Φ : E₀ → ℝ → ℝ) (S : Set E₀) (v : ℝ) :
    phiInf Φ S v = sInf ((fun x => Φ x v) '' S) := by rfl

variable {Φ : E₀ → ℝ → ℝ} {S : Set E₀} {v : ℝ}
lemma le_phiSup (hb : BddAbove ((fun x => Φ x v) '' S)) {x : E₀} (hx : x ∈ S) :
    Φ x v ≤ phiSup Φ S v := (phiSup_apply Φ S v).symm ▸ le_csSup hb ⟨x, hx, rfl⟩
lemma phiInf_le (hb : BddBelow ((fun x => Φ x v) '' S)) {x : E₀} (hx : x ∈ S) :
    phiInf Φ S v ≤ Φ x v := (phiInf_apply Φ S v).symm ▸ csInf_le hb ⟨x, hx, rfl⟩
lemma phiSup_le {M : ℝ} (hne : S.Nonempty) (hM : ∀ x ∈ S, Φ x v ≤ M) : phiSup Φ S v ≤ M :=
  (phiSup_apply Φ S v).symm ▸ csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)
lemma le_phiInf {m : ℝ} (hne : S.Nonempty) (hm : ∀ x ∈ S, m ≤ Φ x v) : m ≤ phiInf Φ S v :=
  (phiInf_apply Φ S v).symm ▸ le_csInf (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hm x hx)
lemma phiSup_nonneg (h0 : ∀ x ∈ S, 0 ≤ Φ x v) : 0 ≤ phiSup Φ S v :=
  (phiSup_apply Φ S v).symm ▸ Real.sSup_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx)
lemma phiInf_nonneg (h0 : ∀ x ∈ S, 0 ≤ Φ x v) : 0 ≤ phiInf Φ S v :=
  (phiInf_apply Φ S v).symm ▸ Real.sInf_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx)
end SupInf

/-- Condition `(Φ_λ)` allowing `λ(r) ∈ (0, 1]` (covering both `λ(r) → 0` and `λ ≡ 1`). -/
structure HasPhiLambda {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (s R : ℝ) (lam : ℝ → ℝ) (A : ℝ) : Prop where
  hs : 0 < s
  hR : 0 < R
  hA : 0 < A
  lam_cont : ContinuousOn lam (Set.Ioo 0 R)
  lam_mono : MonotoneOn lam (Set.Ioo 0 R)
  lam_mem : ∀ r ∈ Set.Ioo 0 R, lam r ∈ Set.Ioc 0 1
  osc_ratio : ∀ ⦃y z⦄ ⦃r : ℝ⦄, 0 < r → r < R → ball y r ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
    ∀ ⦃v : ℝ⦄, r ^ (1 + (n : ℝ) / s) ≤ lam r * v → lam r * v ≤ 1 →
    ∀ x₁ ∈ ball y r, ∀ x₂ ∈ ball y r,
      Φ x₁ (lam r * v / r ^ (1 + (n : ℝ) / s)) ≤ A * Φ x₂ (lam r * v / r ^ (1 + (n : ℝ) / s))

/-- Strict `(Φ_λ)` condition adding `λ(r) < 1`, `λ(r) → 0`, and `r / λ(r) → 0`. -/
structure IsPhiLambdaStrict {n : ℕ} (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (s R : ℝ) (lam : ℝ → ℝ) (A : ℝ) : Prop
    extends HasPhiLambda Φ Ω s R lam A where
  lam_lt_one : ∀ r ∈ Set.Ioo 0 R, lam r < 1
  tendsto_zero : Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  tendsto_div_zero : Filter.Tendsto (fun r => r / lam r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

namespace HasPhiLambda
variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s R : ℝ} {lam : ℝ → ℝ} {A : ℝ}

lemma lam_pos (h : HasPhiLambda Φ Ω s R lam A) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) : 0 < lam r :=
  (h.lam_mem r hr).1
lemma lam_le_one (h : HasPhiLambda Φ Ω s R lam A) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) : lam r ≤ 1 :=
  (h.lam_mem r hr).2
lemma lam_le_of_le (h : HasPhiLambda Φ Ω s R lam A) {r ρ : ℝ} (hr : r ∈ Set.Ioo 0 R)
    (hρ : ρ ∈ Set.Ioo 0 R) (hrρ : r ≤ ρ) : lam r ≤ lam ρ := h.lam_mono hr hρ hrρ

section Ball
variable (h : HasPhiLambda Φ Ω s R lam A) {y z : EuclideanSpace ℝ (Fin n)} {r : ℝ}
  (hr0 : 0 < r) (hrR : r < R) (hyz : ball y r ⊆ ball z R) (hzΩ : ball z R ⊆ (Ω : Set _))
  {v : ℝ} (hlo : r ^ (1 + (n : ℝ) / s) ≤ lam r * v) (hhi : lam r * v ≤ 1)
include h hr0 hrR hyz hzΩ hlo hhi

theorem bddAbove_ball :
    BddAbove ((fun x => Φ x (lam r * v / r ^ (1 + (n : ℝ) / s))) '' ball y r) :=
  ⟨A * Φ y _, fun _ ⟨x₁, hx₁, hfx⟩ => (le_of_eq hfx.symm).trans
    (h.osc_ratio hr0 hrR hyz hzΩ hlo hhi x₁ hx₁ y (mem_ball_self hr0))⟩

theorem bddBelow_ball :
    BddBelow ((fun x => Φ x (lam r * v / r ^ (1 + (n : ℝ) / s))) '' ball y r) :=
  ⟨Φ y _ / A, fun _ ⟨x₂, hx₂, hfx⟩ => ((div_le_iff₀' h.hA).mpr
    (h.osc_ratio hr0 hrR hyz hzΩ hlo hhi y (mem_ball_self hr0) x₂ hx₂)).trans (le_of_eq hfx)⟩

theorem phiSup_le_mul_phiInf : phiSup Φ (ball y r) (lam r * v / r ^ (1 + (n : ℝ) / s)) ≤
    A * phiInf Φ (ball y r) (lam r * v / r ^ (1 + (n : ℝ) / s)) :=
  let hne : (ball y r).Nonempty := ⟨y, mem_ball_self hr0⟩
  (div_le_iff₀' h.hA).mp (le_phiInf hne fun x₂ hx₂ => (div_le_iff₀' h.hA).mpr
    (phiSup_le hne fun x₁ hx₁ => h.osc_ratio hr0 hrR hyz hzΩ hlo hhi x₁ hx₁ x₂ hx₂))
end Ball

theorem pos_phiInf_ball (h : HasPhiLambda Φ Ω s R lam A) {p q : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p q) {y z} {r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (hyz : ball y r ⊆ ball z R) (hzΩ : ball z R ⊆ (Ω : Set _)) {v : ℝ}
    (hlo : r ^ (1 + (n : ℝ) / s) ≤ lam r * v) (hhi : lam r * v ≤ 1) :
    0 < phiInf Φ (ball y r) (lam r * v / r ^ (1 + (n : ℝ) / s)) :=
  let hw := zero_lt_one.trans_le ((one_le_div (Real.rpow_pos_of_pos hr0 _)).2 hlo)
  lt_of_lt_of_le (div_pos (hΦ.pos_of_pos y (hzΩ (hyz (mem_ball_self hr0))) _ hw) h.hA)
    (le_phiInf ⟨y, mem_ball_self hr0⟩ fun x₂ hx₂ => (div_le_iff₀' h.hA).mpr
      (h.osc_ratio hr0 hrR hyz hzΩ hlo hhi y (mem_ball_self hr0) x₂ hx₂))
end HasPhiLambda

/-- Condition `(λ)`: `λ(r) ≥ λ(ρ) (r / ρ)^b` for `0 < r < ρ < R`. -/
def HasLambdaDecay (R : ℝ) (lam : ℝ → ℝ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ ⦃r ρ : ℝ⦄, 0 < r → r < ρ → ρ < R → lam ρ * (r / ρ) ^ b ≤ lam r
theorem hasLambdaDecay_def : HasLambdaDecay = fun R lam b =>
    0 ≤ b ∧ ∀ ⦃r ρ : ℝ⦄, 0 < r → r < ρ → ρ < R → lam ρ * (r / ρ) ^ b ≤ lam r := by rfl
@[simp] theorem hasLambdaDecay_iff (R : ℝ) (lam : ℝ → ℝ) (b : ℝ) : HasLambdaDecay R lam b ↔
    0 ≤ b ∧ ∀ ⦃r ρ : ℝ⦄, 0 < r → r < ρ → ρ < R → lam ρ * (r / ρ) ^ b ≤ lam r := by exact Iff.rfl

private lemma one_lt_log_one_div {r : ℝ} (hr0 : 0 < r) (hr : r < Real.exp (-1)) :
    1 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv]; linarith [(Real.log_lt_log hr0 hr).trans_eq (Real.log_exp (-1))]

private lemma pos_log_one_div {r : ℝ} (hr0 : 0 < r) (hr : r < Real.exp (-1)) :
    0 < Real.log (1 / r) := zero_lt_one.trans (one_lt_log_one_div hr0 hr)

private lemma mul_log_one_div_mono {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hρ : ρ ≤ Real.exp (-1)) : r * Real.log (1 / r) ≤ ρ * Real.log (1 / ρ) := by
  have hρp := hr.trans_le hrρ
  have hlg : 1 ≤ Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]; linarith [(Real.log_le_log hρp hρ).trans_eq (Real.log_exp (-1))]
  have hm : r * Real.log (ρ / r) ≤ ρ - r := (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hρp hr)) hr.le).trans_eq (by field_simp [hr.ne'])
  have hsp : Real.log (1 / r) = Real.log (1 / ρ) + Real.log (ρ / r) := by
    rw [← Real.log_mul (one_div_pos.mpr hρp).ne' (div_pos hρp hr).ne']
    congr 1; field_simp [hr.ne', hρp.ne']
  exact (le_of_eq (by rw [hsp, mul_add])).trans ((add_le_add_right
    (hm.trans (le_mul_of_one_le_right (sub_nonneg.mpr hrρ) hlg)) _).trans_eq (by ring))

lemma logNegPow_mem_Ioc {α r R : ℝ} (hα : 0 ≤ α) (hr0 : 0 < r) (hrR : r < R)
    (hR : R ≤ Real.exp (-1)) : (Real.log (1 / r)) ^ (-α) ∈ Set.Ioc 0 1 :=
  let h1 := one_lt_log_one_div hr0 (hrR.trans_le hR)
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans h1) _,
    Real.rpow_le_one_of_one_le_of_nonpos h1.le (neg_nonpos.mpr hα)⟩

lemma logNegPow_monotoneOn {α R : ℝ} (hα : 0 ≤ α) (hR : R ≤ Real.exp (-1)) :
    MonotoneOn (fun r => (Real.log (1 / r)) ^ (-α)) (Set.Ioo 0 R) := fun _ hr _ hρ hrρ =>
  Real.rpow_le_rpow_of_nonpos (pos_log_one_div hρ.1 (hρ.2.trans_le hR))
    (Real.log_le_log (one_div_pos.mpr hρ.1) (one_div_le_one_div_of_le hr.1 hrρ))
    (neg_nonpos.mpr hα)

lemma logNegPow_continuousOn {α R : ℝ} (hR : R ≤ 1) :
    ContinuousOn (fun r => (Real.log (1 / r)) ^ (-α)) (Set.Ioo 0 R) := fun _ hr =>
  ((Real.continuousAt_log (one_div_pos.mpr hr.1).ne' |>.comp
    (continuousAt_const.div continuousAt_id hr.1.ne')).rpow continuousAt_const
    (Or.inl (Real.log_pos (one_lt_one_div hr.1 (hr.2.trans_le hR))).ne')).continuousWithinAt

/-- For `β ≥ 0`, `p < q`, `λ(r) = (log (1 / r))^{-β / (q - p)}` satisfies `(λ)`. -/
theorem logNegPow_hasLambdaDecay {p q β R : ℝ} (hpq : p < q) (hβ : 0 ≤ β)
    (hR : R ≤ Real.exp (-1)) :
    HasLambdaDecay R (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) (β / (q - p)) := by
  have hα : 0 ≤ β / (q - p) := div_nonneg hβ (sub_pos.mpr hpq).le
  refine ⟨hα, fun r ρ hr0 hrρ hρR => ?_⟩
  have hlr := pos_log_one_div hr0 ((hrρ.trans hρR).trans_le hR)
  have hlρ := pos_log_one_div (hr0.trans hrρ) (hρR.trans_le hR)
  have hpow := Real.rpow_le_rpow (mul_nonneg hr0.le hlr.le)
    (mul_log_one_div_mono hr0 hrρ.le (hρR.trans_le hR).le) hα
  rw [Real.mul_rpow hr0.le hlr.le, Real.mul_rpow (hr0.trans hrρ).le hlρ.le] at hpow
  have hρp := Real.rpow_pos_of_pos (hr0.trans hrρ) (β / (q - p))
  dsimp only; rw [neg_div, Real.rpow_neg hlρ.le, Real.rpow_neg hlr.le,
    Real.div_rpow hr0.le (hr0.trans hrρ).le, inv_mul_eq_div, inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hlρ _) (Real.rpow_pos_of_pos hlr _), one_mul]
  exact ((div_le_div_of_nonneg_right hpow hρp.le).trans_eq
    (mul_div_cancel_left₀ _ hρp.ne')).trans_eq' (by ring)
end PhiLambda

/-! ## Section 4: Remarks 1.1 and 1.2 -/

section Remarks
variable {n : ℕ}

/-- Variable-exponent model `Φ(x, v) = v^{p(x)}` satisfies `(Φ)` when `1 < p_- ≤ p(x) ≤ p_+`. -/
theorem isGenOrliczGrowth_variableExponent {pExp : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {pMin pMax : ℝ} (hpMin : 1 < pMin)
    (hpMinMax : pMin < pMax) (hp_meas : AEStronglyMeasurable pExp (volume.restrict (Ω : Set _)))
    (hp_bounds : ∀ x ∈ (Ω : Set _), pExp x ∈ Set.Icc pMin pMax) :
    IsGenOrliczGrowth (fun x v => v ^ pExp x) Ω pMin pMax where
  hp := hpMin; hpq := hpMinMax
  meas v hv := by
    rcases eq_or_lt_of_le hv with rfl | hvp
    · exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr ((ae_restrict_mem
        Ω.isOpen.measurableSet).mono fun x hx => (Real.zero_rpow ((zero_lt_one.trans
          hpMin).trans_le (hp_bounds x hx).1).ne').symm)
    · exact (funext fun x => Real.rpow_def_of_pos hvp _ : (fun x => v ^ pExp x) =
        fun x => Real.exp (Real.log v * pExp x)) ▸ (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hp_meas
  nonneg _ _ _ hv := Real.rpow_nonneg hv _
  zero_eq x hx := Real.zero_rpow ((zero_lt_one.trans hpMin).trans_le (hp_bounds x hx).1).ne'
  pos_of_pos _ _ _ hv := Real.rpow_pos_of_pos hv _
  mono x hx _ hv _ _ hvw := Real.rpow_le_rpow hv hvw (by linarith [(hp_bounds x hx).1])
  growth x hx v w hv hvw := by
    rw [← Real.div_rpow (hv.le.trans hvw) hv.le]
    exact ⟨Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 hvw) (hp_bounds x hx).1,
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 hvw) (hp_bounds x hx).2⟩

/-- Remark 1.1 (variable exponent): `osc_{B_r} p ≤ L / log(1/r)` implies `(Φ_λ)` with `λ ≡ 1`
and `A = exp(L * (1 + n / s))` on `(0, min R₀ 1)`. -/
theorem rem1_1_variableExponent {pExp : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s L R₀ : ℝ} (hs : 0 < s) (hL : 0 < L) (hR₀ : 0 < R₀)
    (hp_osc : ∀ ⦃y⦄ ⦃r : ℝ⦄, 0 < r → r < R₀ → ball y r ⊆ (Ω : Set _) → ∀ x₁ ∈ ball y r,
      ∀ x₂ ∈ ball y r, |pExp x₁ - pExp x₂| ≤ L / Real.log (1 / r)) :
    HasPhiLambda (fun x v => v ^ pExp x) Ω s (min R₀ 1) (fun _ => 1)
      (Real.exp (L * (1 + (n : ℝ) / s))) where
  hs := hs; hR := lt_min hR₀ zero_lt_one; hA := Real.exp_pos _
  lam_cont := continuousOn_const; lam_mono := monotoneOn_const; lam_mem _ _ := ⟨zero_lt_one, le_rfl⟩
  osc_ratio y z r hr0 hrR hyz hzΩ v hlo hhi x₁ hx₁ x₂ hx₂ := by
    rw [one_mul] at hlo hhi ⊢
    have hlog := Real.log_pos (one_lt_one_div hr0 (hrR.trans_le (min_le_right _ _)))
    let w := v / r ^ (1 + (n : ℝ) / s); have hw1 : 1 ≤ w := (one_le_div (by positivity)).2 hlo
    have hwp : 0 < w := zero_lt_one.trans_le hw1
    have hw_le : w ≤ (1 / r) ^ (1 + (n : ℝ) / s) := by
      rw [one_div, Real.inv_rpow hr0.le, ← one_div]
      exact div_le_div_of_nonneg_right hhi (Real.rpow_nonneg hr0.le _)
    have h3 : ((1 / r) ^ (1 + (n : ℝ) / s)) ^ (L / Real.log (1 / r)) =
        Real.exp (L * (1 + (n : ℝ) / s)) := by
      rw [← Real.rpow_mul (one_div_nonneg.mpr hr0.le), Real.rpow_def_of_pos (one_div_pos.mpr hr0)]
      congr 1; field_simp [hlog.ne']
    have hle := (Real.rpow_le_rpow_of_exponent_le hw1 ((le_abs_self _).trans (hp_osc hr0
      (hrR.trans_le (min_le_left _ _)) (hyz.trans hzΩ) x₁ hx₁ x₂ hx₂))).trans
      (h3 ▸ Real.rpow_le_rpow hwp.le hw_le (div_nonneg hL.le hlog.le))
    exact (le_of_eq (by rw [← Real.rpow_add hwp, sub_add_cancel])).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hwp.le _))

/-- Double-phase model `Φ(x, v) = v^p + a(x) v^q` satisfies `(Φ)` when `1 < p < q`, `a ≥ 0`. -/
theorem isGenOrliczGrowth_doublePhase {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set _)))
    (ha_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ a x) :
    IsGenOrliczGrowth (fun x v => v ^ p + a x * v ^ q) Ω p q where
  hp := hp; hpq := hpq
  meas _ _ := aestronglyMeasurable_const.add (ha_meas.mul aestronglyMeasurable_const)
  nonneg x hx _ hv := add_nonneg (Real.rpow_nonneg hv p)
    (mul_nonneg (ha_nonneg x hx) (Real.rpow_nonneg hv q))
  zero_eq _ _ := by simp [(by linarith : p ≠ 0), (by linarith : q ≠ 0)]
  pos_of_pos x hx _ hv := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hv p)
    (mul_nonneg (ha_nonneg x hx) (Real.rpow_nonneg hv.le q))
  mono x hx _ hv _ _ hvw := add_le_add (Real.rpow_le_rpow hv hvw (by linarith))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hvw (by linarith)) (ha_nonneg x hx))
  growth x hx v w hv hvw := by
    have hΦv := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hv p)
      (mul_nonneg (ha_nonneg x hx) (Real.rpow_nonneg hv.le q))
    have hpow (r : ℝ) : w ^ r = (w / v) ^ r * v ^ r := by
      rw [Real.div_rpow (hv.le.trans hvw) hv.le, div_mul_cancel₀ _ (by positivity)]
    have hpl := Real.rpow_le_rpow_of_exponent_le ((one_le_div hv).2 hvw) hpq.le
    refine ⟨(le_div_iff₀ hΦv).mpr ?_, (div_le_iff₀ hΦv).mpr ?_⟩ <;> rw [hpow p, hpow q, mul_add]
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpl
        (Real.rpow_nonneg hv.le q)) (ha_nonneg x hx)) _).trans_eq' (by ring)
    · exact (add_le_add (mul_le_mul_of_nonneg_right hpl (Real.rpow_nonneg hv.le p))
        le_rfl).trans_eq (by ring)

private lemma rpow_log_bound {ε₀ β : ℝ} (hε₀ : 0 < ε₀) : ∃ R₁ > 0,
    ∀ ⦃r : ℝ⦄, 0 < r → r < min (Real.exp (-1)) R₁ → r ^ ε₀ * (Real.log (1 / r)) ^ β ≤ 1 := by
  obtain ⟨R₁, hR₁, hbd⟩ := mem_nhdsWithin_iff.mp
    ((isLittleO_abs_log_rpow_rpow_nhdsGT_zero β (neg_lt_zero.mpr hε₀)).bound zero_lt_one)
  refine ⟨R₁, hR₁, fun r hr0 hrR => ?_⟩
  have hb := hbd ⟨(by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrR.trans_le (min_le_right _ _)), hr0⟩
  dsimp only [Set.mem_ofPred_eq] at hb
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), one_mul] at hb
  rw [one_div, Real.log_inv, ← abs_of_neg (Real.log_neg hr0 ((hrR.trans_le (min_le_left _ _)).trans
    (Real.exp_lt_one_iff.mpr (by norm_num))))]
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hr0.le _)).trans_eq
    (by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero])

/-- When `0 < β`, `p < q`, and `R ≤ exp (-1)`, `HasPhiLambda` with `logNegPow` upgrades to
`IsPhiLambdaStrict`. -/
theorem HasPhiLambda.toIsPhiLambdaStrict_logNegPow {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s R A p q β : ℝ} (hpq : p < q) (hβ : 0 < β)
    (hR : R ≤ Real.exp (-1))
    (h : HasPhiLambda Φ Ω s R (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) A) :
    IsPhiLambdaStrict Φ Ω s R (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) A where
  toHasPhiLambda := h
  lam_lt_one r hr := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_log_one_div hr.1 (hr.2.trans_le hR))
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (sub_pos.mpr hpq))
  tendsto_zero := ((tendsto_rpow_neg_atTop (div_pos hβ (sub_pos.mpr hpq))).comp
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.congr fun r => (one_div r).symm))).congr
    fun r => by simp [neg_div]
  tendsto_div_zero := by
    obtain ⟨R₁, hR₁, hbd⟩ := rpow_log_bound (ε₀ := (1 / 2 : ℝ)) (β := β / (q - p)) (by norm_num)
    have h0 : Filter.Tendsto (fun r : ℝ => r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℝ => r ^ (1 / 2 : ℝ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by norm_num))
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 (min (Real.exp (-1)) R₁) :=
      Ioo_mem_nhdsGT (lt_min (Real.exp_pos (-1)) hR₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (hmem.mono fun r hr => div_nonneg hr.1.le (Real.rpow_nonneg
        (pos_log_one_div hr.1 (hr.2.trans_le (min_le_left _ _))).le _))
      (hmem.mono fun r hr => ?_)
    have hr_split : r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hr.1]; norm_num
    rw [neg_div, Real.rpow_neg (pos_log_one_div hr.1 (hr.2.trans_le (min_le_left _ _))).le,
      div_inv_eq_mul]
    calc r * Real.log (1 / r) ^ (β / (q - p))
        = r ^ (1 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * Real.log (1 / r) ^ (β / (q - p))) := by
          rw [← mul_assoc, ← hr_split]
      _ ≤ r ^ (1 / 2 : ℝ) :=
          mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _) (hbd hr.1 hr.2)

/-- Remark 1.1 (repaired double-phase): `(Φ_λ)` and `(λ)` hold with `A = 1 + K` and small `R > 0`
for `s > n(q-p)/(e+p-q)` (or `s ≥ n(q-p)/(e+p-q)` when `β = 0`). -/
theorem rem1_1_doublePhase_repaired {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q e β K R₀ s : ℝ} (hpq : p < q)
    (ha_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ a x) (hqpe : q - p < e) (hβ : 0 ≤ β) (hK : 0 < K)
    (hR₀ : 0 < R₀) (hs_pos : 0 < s) (ha_osc : ∀ ⦃y⦄ ⦃r : ℝ⦄, 0 < r → r < R₀ →
      ball y r ⊆ (Ω : Set _) → ∀ x₁ ∈ ball y r, ∀ x₂ ∈ ball y r,
        |a x₁ - a x₂| ≤ K * r ^ e * (Real.log (1 / r)) ^ β)
    (hs : (n : ℝ) * (q - p) / (e + p - q) < s ∨
      (β = 0 ∧ (n : ℝ) * (q - p) / (e + p - q) ≤ s)) :
    ∃ R > 0, R ≤ min R₀ (Real.exp (-1)) ∧ HasPhiLambda (fun x v => v ^ p + a x * v ^ q) Ω s R
      (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) (1 + K) ∧
      HasLambdaDecay R (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) (β / (q - p)) := by
  have hqp := sub_pos.mpr hpq; have heqp : 0 < e + p - q := by linarith
  let ε₀ := e - (1 + (n : ℝ) / s) * (q - p)
  have hε₀ : ε₀ = (e + p - q) - (n : ℝ) * (q - p) / s := by dsimp [ε₀]; ring
  obtain ⟨R, hR_pos, hR_min, hR_bd⟩ : ∃ R > 0, R ≤ min R₀ (Real.exp (-1)) ∧
      ∀ ⦃r : ℝ⦄, 0 < r → r < R → r ^ ε₀ * (Real.log (1 / r)) ^ β ≤ 1 := by
    rcases hs with hs_gt | ⟨rfl, hs_ge⟩
    · have hε₀_pos : 0 < ε₀ := by
        rw [hε₀, sub_pos, div_lt_iff₀ hs_pos]
        exact ((div_lt_iff₀ heqp).mp hs_gt).trans_eq (by ring)
      obtain ⟨R₁, hR₁, hRb⟩ := rpow_log_bound (β := β) (ε₀ := ε₀) hε₀_pos
      exact ⟨min R₀ (min (Real.exp (-1)) R₁), lt_min hR₀ (lt_min (Real.exp_pos _) hR₁),
        min_le_min le_rfl (min_le_left _ _), fun _ hr0 hrR =>
          hRb hr0 (hrR.trans_le (min_le_right _ _))⟩
    · refine ⟨min R₀ (Real.exp (-1)), lt_min hR₀ (Real.exp_pos _), le_rfl, fun r hr0 hrR => ?_⟩
      simpa using Real.rpow_le_one hr0.le ((hrR.trans_le (min_le_right _ _)).trans
        (Real.exp_lt_one_iff.mpr (by norm_num))).le (by
          rw [hε₀, sub_nonneg, div_le_iff₀ hs_pos]
          exact ((div_le_iff₀ heqp).mp hs_ge).trans_eq (by ring))
  have hR_exp := hR_min.trans (min_le_right _ _); have hα := div_nonneg hβ hqp.le
  refine ⟨R, hR_pos, hR_min, ⟨hs_pos, hR_pos, by linarith, ?_, ?_, ?_, ?_⟩,
    logNegPow_hasLambdaDecay hpq hβ hR_exp⟩
  · simpa only [neg_div] using logNegPow_continuousOn (α := β / (q - p))
      (hR_exp.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  · simpa only [neg_div] using logNegPow_monotoneOn (α := β / (q - p)) hα hR_exp
  · intro r hr; simpa only [neg_div] using logNegPow_mem_Ioc (α := β / (q - p)) hα hr.1 hr.2 hR_exp
  intro y z r hr0 hrR hyz hzΩ v hlo hhi x₁ hx₁ x₂ hx₂
  let w := (Real.log (1 / r)) ^ (-β / (q - p)) * v / r ^ (1 + (n : ℝ) / s)
  have hwp : 0 < w := zero_lt_one.trans_le ((one_le_div (Real.rpow_pos_of_pos hr0 _)).2 hlo)
  have hw_qp : w ^ (q - p) ≤ r ^ (-(1 + (n : ℝ) / s) * (q - p)) :=
    (Real.rpow_le_rpow hwp.le ((div_le_div_of_nonneg_right hhi (by positivity)).trans_eq
      (by rw [one_div, ← Real.rpow_neg hr0.le])) hqp.le).trans_eq (Real.rpow_mul hr0.le _ _).symm
  have ha₁₂ : a x₁ ≤ a x₂ + K * r ^ e * (Real.log (1 / r)) ^ β := by
    linarith [(abs_le.mp (ha_osc hr0 (hrR.trans_le (hR_min.trans (min_le_left _ _)))
      (hyz.trans hzΩ) x₁ hx₁ x₂ hx₂)).2]
  have hlog_nn : 0 ≤ Real.log (1 / r) := (pos_log_one_div hr0 (hrR.trans_le hR_exp)).le
  have hKt : K * r ^ e * (Real.log (1 / r)) ^ β * w ^ (q - p) ≤ K :=
    ((mul_le_mul_of_nonneg_left hw_qp (by positivity)).trans_eq (by
      rw [show K * r ^ e * (Real.log (1 / r)) ^ β * r ^ (-(1 + (n : ℝ) / s) * (q - p)) =
        K * ((r ^ e * r ^ (-(1 + (n : ℝ) / s) * (q - p))) * (Real.log (1 / r)) ^ β) by ring,
        ← Real.rpow_add hr0, show e + -(1 + (n : ℝ) / s) * (q - p) = ε₀ by dsimp [ε₀]; ring])
      ).trans ((mul_le_mul_of_nonneg_left (hR_bd hr0 hrR) hK.le).trans_eq (mul_one K))
  have h1 : a x₁ * w ^ q ≤ a x₂ * w ^ q + K * w ^ p :=
    ((mul_le_mul_of_nonneg_right ha₁₂ (Real.rpow_nonneg hwp.le q)).trans_eq (by
      rw [show w ^ q = w ^ (q - p) * w ^ p by rw [← Real.rpow_add hwp, sub_add_cancel]]; ring)
      ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKt (by positivity)))
  linarith [mul_nonneg hK.le
    (mul_nonneg (ha_nonneg x₂ (hzΩ (hyz hx₂))) (Real.rpow_nonneg hwp.le q))]

/-- Counterexample part 1 (Remark 1.1): `A = K^{q - p}` fails whenever `0 < K < 1`. -/
theorem rem1_1_doublePhase_counterexample_A {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q K s R : ℝ} {lam : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hpq : p < q) (hK0 : 0 < K) (hK1 : K < 1)
    (ha_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ a x) (hR_pos : 0 < R) (hzΩ : ball z R ⊆ (Ω : Set _)) :
    ¬ HasPhiLambda (fun x v => v ^ p + a x * v ^ q) Ω s R lam (K ^ (q - p)) := by
  intro h; let r := min (R / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hR_pos) (by norm_num)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR_pos)
  have hm : lam r * (1 / lam r) = 1 := mul_one_div_cancel (h.lam_pos ⟨hr0, hrR⟩).ne'
  have hlo : r ^ (1 + (n : ℝ) / s) ≤ lam r * (1 / lam r) :=
    hm.symm ▸ Real.rpow_le_one hr0.le ((min_le_right _ _).trans (by norm_num))
      (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg n) h.hs.le))
  have hosc := h.osc_ratio hr0 hrR (ball_subset_ball hrR.le) hzΩ hlo hm.le z (mem_ball_self hr0) z
    (mem_ball_self hr0)
  rw [hm] at hosc; have hwp : 0 < 1 / r ^ (1 + (n : ℝ) / s) := by positivity
  have hΦz : 0 < (1 / r ^ (1 + (n : ℝ) / s)) ^ p + a z * (1 / r ^ (1 + (n : ℝ) / s)) ^ q :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hwp p)
      (mul_nonneg (ha_nonneg z (hzΩ (mem_ball_self hR_pos))) (Real.rpow_nonneg hwp.le q))
  linarith [(le_mul_iff_one_le_left hΦz).mp hosc, Real.rpow_lt_one hK0.le hK1 (sub_pos.mpr hpq)]

private lemma abs_min_sub_min_le (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  have h (u v : ℝ) : min u c ≤ |u - v| + min v c := by
    rw [add_min]
    exact le_min ((min_le_left _ _).trans (by linarith [le_abs_self (u - v)]))
      ((min_le_right _ _).trans (by linarith [abs_nonneg (u - v)]))
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (h x y),
    sub_le_iff_le_add.mpr (by rw [abs_sub_comm]; exact h y x)⟩

private lemma rpow_log_monoOn {e β t₀ : ℝ} (he : 0 < e) (hβ : 0 < β)
    (ht₀_exp : t₀ < Real.exp (-1)) (ht₀_a : t₀ ≤ Real.exp (-(β / e))) :
    MonotoneOn (fun t => t ^ e * (Real.log (1 / t)) ^ β) (Set.Icc 0 t₀) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_p
  · simp only [Real.zero_rpow he.ne', zero_mul]
    rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂_p; · simp [he.ne']
    exact mul_nonneg (Real.rpow_nonneg ht₂.1 e)
      (Real.rpow_nonneg (pos_log_one_div ht₂_p (ht₂.2.trans_lt ht₀_exp)).le β)
  have ht₂_p := ht₁_p.trans_le ht₁₂; let γ := e / β; have hγ : 0 < γ := div_pos he hβ
  have hmul := mul_log_one_div_mono (Real.rpow_pos_of_pos ht₁_p γ)
    (Real.rpow_le_rpow ht₁_p.le ht₁₂ hγ.le) ((Real.rpow_le_rpow ht₂_p.le (ht₂.2.trans ht₀_a)
      hγ.le).trans_eq (by rw [← Real.exp_mul]; congr 1; dsimp [γ]; field_simp [he.ne', hβ.ne']))
  have hleq (t : ℝ) (ht : 0 < t) : Real.log (1 / t ^ γ) = γ * Real.log (1 / t) := by
    rw [one_div, ← Real.inv_rpow ht.le, Real.log_rpow (inv_pos.mpr ht), one_div]
  rw [hleq t₁ ht₁_p, hleq t₂ ht₂_p] at hmul
  have hl₁ := pos_log_one_div ht₁_p ((ht₁₂.trans ht₂.2).trans_lt ht₀_exp)
  have hl₂ := pos_log_one_div ht₂_p (ht₂.2.trans_lt ht₀_exp)
  have hp := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht₁_p.le γ) hl₁.le)
    ((mul_le_mul_iff_right₀ hγ).mp (by linarith) :
      t₁ ^ γ * Real.log (1 / t₁) ≤ t₂ ^ γ * Real.log (1 / t₂)) hβ.le
  rwa [Real.mul_rpow (Real.rpow_nonneg ht₁_p.le γ) hl₁.le,
    Real.mul_rpow (Real.rpow_nonneg ht₂_p.le γ) hl₂.le,
    ← Real.rpow_mul ht₁_p.le, ← Real.rpow_mul ht₂_p.le, div_mul_cancel₀ e hβ.ne'] at hp

private lemma rpow_log_diff_le {e β t₀ r u₁ u₂ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hβ : 0 < β)
    (ht₀_p : 0 < t₀) (ht₀_exp : t₀ < Real.exp (-1))
    (hg_mono : MonotoneOn (fun t => t ^ e * (Real.log (1 / t)) ^ β) (Set.Icc 0 t₀))
    (hr0 : 0 < r) (hr_exp : r < Real.exp (-1)) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ t₀)
    (hdu : u₂ - u₁ ≤ 2 * r) :
    u₂ ^ e * (Real.log (1 / u₂)) ^ β - u₁ ^ e * (Real.log (1 / u₁)) ^ β ≤
      max 4 (4 * (Real.log (1 / t₀)) ^ β) * r ^ e * (Real.log (1 / r)) ^ β := by
  let M₀ := max 4 (4 * (Real.log (1 / t₀)) ^ β); have hr_nn := Real.rpow_nonneg hr0.le e
  have hlog_r := one_lt_log_one_div hr0 hr_exp
  by_cases hu₁_s : u₁ ≤ 2 * r
  · have hg_le := hg_mono ⟨hu₁.trans hu₁₂, hu₂⟩
      (⟨le_min (by linarith) ht₀_p.le, min_le_right _ _⟩ : min (4 * r) t₀ ∈ Set.Icc 0 t₀)
      (le_min (by linarith) hu₂)
    have hg1 : 0 ≤ u₁ ^ e * (Real.log (1 / u₁)) ^ β := by
      simpa [he.ne'] using hg_mono ⟨le_rfl, ht₀_p.le⟩ ⟨hu₁, hu₁₂.trans hu₂⟩ hu₁
    refine (by linarith : u₂ ^ e * (Real.log (1 / u₂)) ^ β - u₁ ^ e * (Real.log (1 / u₁)) ^ β ≤
      (min (4 * r) t₀) ^ e * (Real.log (1 / min (4 * r) t₀)) ^ β).trans ?_
    have hm4 : 0 < min (4 * r) t₀ := lt_min (mul_pos (by norm_num) hr0) ht₀_p
    have hlog_m := pos_log_one_div hm4 ((min_le_right _ _).trans_lt ht₀_exp)
    have h4e : (4 : ℝ) ^ e ≤ 4 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) he1
    have hpow_le : (min (4 * r) t₀) ^ e ≤ 4 * r ^ e := (Real.rpow_le_rpow hm4.le (min_le_left _ _)
      he.le).trans ((Real.mul_rpow (by norm_num) hr0.le).trans_le (mul_le_mul_of_nonneg_right h4e
      hr_nn))
    have hl_le : (Real.log (1 / min (4 * r) t₀)) ^ β ≤
        max 1 ((Real.log (1 / t₀)) ^ β) * (Real.log (1 / r)) ^ β := by
      refine (Real.rpow_le_rpow hlog_m.le (Real.log_le_log (one_div_pos.mpr hm4)
        (one_div_le_one_div_of_le (lt_min hr0 ht₀_p) (min_le_min (by linarith) le_rfl)))
        hβ.le).trans ?_
      rcases min_cases r t₀ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (zero_lt_one.trans hlog_r).le β))
      · rw [h]; exact ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left (Real.one_le_rpow
          hlog_r.le hβ.le) (Real.rpow_nonneg (pos_log_one_div ht₀_p ht₀_exp).le β))).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact (mul_le_mul hpow_le hl_le (Real.rpow_nonneg hlog_m.le β) (by positivity)).trans_eq (by
      rw [← show 4 * max 1 ((Real.log (1 / t₀)) ^ β) = max 4 (4 * (Real.log (1 / t₀)) ^ β) by
        rw [mul_max_of_nonneg _ _ (by norm_num), mul_one]]; ring)
  · have hu₁_p : 0 < u₁ := by linarith [lt_of_not_ge hu₁_s]
    have hl₁ := pos_log_one_div hu₁_p ((hu₁₂.trans hu₂).trans_lt ht₀_exp)
    have hl₂ := pos_log_one_div (hu₁_p.trans_le hu₁₂) (hu₂.trans_lt ht₀_exp)
    have h2e : (2 : ℝ) ^ e ≤ 4 := le_trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two he1 : (2 : ℝ) ^ e ≤ 2) (by norm_num)
    have hdp : u₂ ^ e - u₁ ^ e ≤ 4 * r ^ e := (sub_le_iff_le_add'.mpr (by
      simpa [add_sub_cancel] using Real.rpow_add_le_add_rpow hu₁ (sub_nonneg.mpr hu₁₂) he.le he1
      )).trans ((Real.rpow_le_rpow (sub_nonneg.mpr hu₁₂) hdu he.le).trans
        ((Real.mul_rpow zero_le_two hr0.le).le.trans (mul_le_mul_of_nonneg_right h2e hr_nn)))
    exact (((sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₂.le
      (Real.log_le_log (one_div_pos.mpr (hu₁_p.trans_le hu₁₂))
        (one_div_le_one_div_of_le hu₁_p hu₁₂)) hβ.le) (Real.rpow_nonneg (hu₁_p.trans_le hu₁₂).le
      e)) _).trans_eq (by ring)).trans (mul_le_mul hdp (Real.rpow_le_rpow hl₁.le (Real.log_le_log
        (one_div_pos.mpr hu₁_p) (one_div_le_one_div_of_le hr0 (by linarith [lt_of_not_ge hu₁_s])))
        hβ.le) (Real.rpow_nonneg hl₁.le β) (by positivity))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr_nn)
        (Real.rpow_nonneg (zero_lt_one.trans hlog_r).le β))

/-- Counterexample part 2 (Remark 1.1): at `s = n(q - p)/(e + p - q)` with `β > 0`,
`(Φ_λ)` fails for every `R > 0` and `A > 0` on an admissible double-phase weight `a`. -/
theorem rem1_1_doublePhase_counterexample_borderline [NeZero n] {p q e β K : ℝ}
    (hp : 1 < p) (hpq : p < q) (hqpe : q - p < e) (he1 : e ≤ 1) (hβ : 0 < β) (hK : 0 < K) :
    ∃ a : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ a x) ∧
      IsGenOrliczGrowth (fun x v => v ^ p + a x * v ^ q) ⊤ p q ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ∀ r ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)),
        ∀ x₁ ∈ ball y r, ∀ x₂ ∈ ball y r, |a x₁ - a x₂| ≤ K * r ^ e * (Real.log (1 / r)) ^ β) ∧
      (∀ R > 0, ∀ A > 0, ¬ HasPhiLambda (fun x v => v ^ p + a x * v ^ q) ⊤
        ((n : ℝ) * (q - p) / (e + p - q)) R
        (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) A) := by
  have he_pos : 0 < e := (sub_pos.mpr hpq).trans hqpe
  let t₀ := Real.exp (-(max 1 (β / e))) / 4; have ht₀_p : 0 < t₀ := by positivity
  have ht₀_exp : t₀ < Real.exp (-1) := (div_lt_self (Real.exp_pos _) (by norm_num)).trans_le
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_left 1 (β / e))))
  have hg_mono := rpow_log_monoOn he_pos hβ ht₀_exp ((div_le_self (Real.exp_pos _).le
    (by norm_num)).trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right 1 (β / e)))))
  let g (t : ℝ) := t ^ e * (Real.log (1 / t)) ^ β
  let M₀ := max 4 (4 * (Real.log (1 / t₀)) ^ β); have hM₀_p : 0 < M₀ := by positivity
  let a (x : EuclideanSpace ℝ (Fin n)) := (K / M₀) * g (min ‖x‖ t₀)
  have ha_nn (x) : 0 ≤ a x := mul_nonneg (div_pos hK hM₀_p).le (by
    simpa [g, he_pos.ne'] using hg_mono ⟨le_rfl, ht₀_p.le⟩
      ⟨le_min (norm_nonneg _) ht₀_p.le, min_le_right _ _⟩ (le_min (norm_nonneg _) ht₀_p.le))
  refine ⟨a, ha_nn, isGenOrliczGrowth_doublePhase hp hpq (measurable_const.mul
    (((measurable_id.pow_const e).mul (((measurable_const.div measurable_id).log).pow_const β)
      ).comp (continuous_norm.measurable.min measurable_const))).aestronglyMeasurable
      fun x _ => ha_nn x, ?_, ?_⟩
  · intro y r hr x₁ hx₁ x₂ hx₂
    have hdg : |g (min ‖x₁‖ t₀) - g (min ‖x₂‖ t₀)| ≤ M₀ * r ^ e * (Real.log (1 / r)) ^ β := by
      wlog h12 : min ‖x₁‖ t₀ ≤ min ‖x₂‖ t₀ generalizing x₁ x₂
      · rw [abs_sub_comm]; exact this x₂ hx₂ x₁ hx₁ (le_of_not_ge h12)
      have hdt : min ‖x₂‖ t₀ - min ‖x₁‖ t₀ ≤ 2 * r := by
        rw [← abs_of_nonneg (sub_nonneg.mpr h12), abs_sub_comm]
        exact (abs_min_sub_min_le ‖x₁‖ ‖x₂‖ t₀).trans ((abs_norm_sub_norm_le x₁ x₂).trans
          (by rw [← dist_eq_norm]; exact ((dist_triangle_right x₁ x₂ y).trans_lt
            (by linarith [mem_ball.mp hx₁, mem_ball.mp hx₂])).le))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hg_mono ⟨le_min (norm_nonneg _) ht₀_p.le,
        min_le_right _ _⟩ ⟨le_min (norm_nonneg _) ht₀_p.le, min_le_right _ _⟩ h12))]
      exact rpow_log_diff_le he_pos he1 hβ ht₀_p ht₀_exp hg_mono hr.1 hr.2
        (le_min (norm_nonneg _) ht₀_p.le) h12 (min_le_right _ _) hdt
    rw [show a x₁ - a x₂ = (K / M₀) * (g (min ‖x₁‖ t₀) - g (min ‖x₂‖ t₀)) by dsimp [a]; ring,
      abs_mul, abs_of_pos (div_pos hK hM₀_p)]
    exact (mul_le_mul_of_nonneg_left hdg (div_pos hK hM₀_p).le).trans_eq (by field_simp)
  · intro R hR A hA hPhi
    let s := (n : ℝ) * (q - p) / (e + p - q); have hqp := sub_pos.mpr hpq
    have hexp_eq : 1 + (n : ℝ) / s = e / (q - p) := by
      dsimp [s]; field_simp [(Nat.cast_pos.mpr (NeZero.pos n)).ne', hqp.ne', (by linarith :
        0 < e + p - q).ne']; ring
    let C₀ := (A * M₀ * (2 : ℝ) ^ e / K) ^ (1 / β)
    let r := min (min (R / 2) t₀) (Real.exp (-C₀))
    have hr0 : 0 < r := lt_min (lt_min (half_pos hR) ht₀_p) (Real.exp_pos (-C₀))
    have hrR : r < R := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
    have hr_t₀ : r ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
    let lam_r := (Real.log (1 / r)) ^ (-β / (q - p))
    have hm : lam_r * (1 / lam_r) = 1 := mul_one_div_cancel (hPhi.lam_pos ⟨hr0, hrR⟩).ne'
    let x₁ : EuclideanSpace ℝ (Fin n) := (r / 2) • EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have hx₁_n : ‖x₁‖ = r / 2 := (by dsimp [x₁]; rw [norm_smul,
      Real.norm_of_nonneg (half_pos hr0).le, PiLp.norm_single, norm_one, mul_one])
    have hlo : r ^ (1 + (n : ℝ) / s) ≤ lam_r * (1 / lam_r) := hm.symm ▸ Real.rpow_le_one hr0.le
      ((hr_t₀.trans_lt ht₀_exp).trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
      (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg n) hPhi.hs.le))
    have hosc := hPhi.osc_ratio hr0 hrR (ball_subset_ball hrR.le) (Set.subset_univ _) hlo hm.le x₁
      (by rw [mem_ball, dist_zero_right, hx₁_n]; exact half_lt_self hr0) 0 (mem_ball_self hr0)
    rw [hm] at hosc; let w := 1 / r ^ (1 + (n : ℝ) / s); have hwp : 0 < w := by positivity
    have ha0 : a 0 = 0 := (by dsimp [a, g]; simp [ht₀_p.le, he_pos.ne'])
    have ha₁ : a x₁ = (K / M₀) * (r / 2) ^ e * (Real.log (1 / (r / 2))) ^ β :=
      (by dsimp [a, g]; rw [min_eq_left (by linarith [hx₁_n, hr_t₀]), hx₁_n]; ring)
    have hw_qp : w ^ (q - p) = r ^ (-e) := (by dsimp [w]; rw [hexp_eq, one_div,
      ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le]; congr 1; field_simp [hqp.ne'])
    have hlog_big : A * M₀ * (2 : ℝ) ^ e / K < (Real.log (1 / (r / 2))) ^ β := by
      have hr_le : r / 2 < Real.exp (-C₀) := by
        linarith [min_le_right (min (R / 2) t₀) (Real.exp (-C₀)), Real.exp_pos (-C₀)]
      have hC₀ : C₀ ^ β = A * M₀ * (2 : ℝ) ^ e / K := by
        dsimp [C₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
      rw [Real.exp_neg C₀] at hr_le
      exact hC₀ ▸ Real.rpow_lt_rpow (by positivity) ((Real.log_exp C₀).symm.trans_lt
        (Real.log_lt_log (Real.exp_pos C₀) (by
          rw [one_div]; exact (lt_inv_comm₀ (half_pos hr0) (Real.exp_pos C₀)).mp hr_le))) hβ
    have hprod_gt : A < a x₁ * w ^ (q - p) := by
      have hr_c : (r / 2) ^ e * r ^ (-e) = ((2 : ℝ) ^ e)⁻¹ := by
        rw [Real.div_rpow hr0.le zero_le_two, div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hr0,
          add_neg_cancel, Real.rpow_zero, one_mul]
      refine ((mul_lt_mul_of_pos_left hlog_big (by positivity : 0 < K / (M₀ * 2 ^ e))).trans_eq'
        (by field_simp [hK.ne', hM₀_p.ne'])).trans_eq ?_
      rw [ha₁, hw_qp, show (K / M₀) * (r / 2) ^ e * (Real.log (1 / (r / 2))) ^ β * r ^ (-e) =
        (K / M₀) * ((r / 2) ^ e * r ^ (-e)) * (Real.log (1 / (r / 2))) ^ β by ring, hr_c]; ring
    have hcontra : A * w ^ p < a x₁ * w ^ q := (mul_lt_mul_of_pos_right hprod_gt
      (Real.rpow_pos_of_pos hwp p)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add hwp, sub_add_cancel])
    change w ^ p + a x₁ * w ^ q ≤ A * (w ^ p + a 0 * w ^ q) at hosc
    rw [ha0, zero_mul, add_zero] at hosc; linarith [Real.rpow_pos_of_pos hwp p]

/-- Combined counterexample statement for Remark 1.1. -/
theorem rem1_1_doublePhase_counterexample [NeZero n] :
    (∀ {p q K s R : ℝ} {lam : ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
      {z : EuclideanSpace ℝ (Fin n)} {a : EuclideanSpace ℝ (Fin n) → ℝ}, p < q → 0 < K → K < 1 →
      (∀ x ∈ (Ω : Set _), 0 ≤ a x) → 0 < R → ball z R ⊆ (Ω : Set _) →
      ¬ HasPhiLambda (fun x v => v ^ p + a x * v ^ q) Ω s R lam (K ^ (q - p))) ∧
    (∀ {p q e β K : ℝ}, 1 < p → p < q → q - p < e → e ≤ 1 → 0 < β → 0 < K →
      ∃ a : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, 0 ≤ a x) ∧
        IsGenOrliczGrowth (fun x v => v ^ p + a x * v ^ q) ⊤ p q ∧
        (∀ y : EuclideanSpace ℝ (Fin n), ∀ r ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), ∀ x₁ ∈ ball y r,
          ∀ x₂ ∈ ball y r, |a x₁ - a x₂| ≤ K * r ^ e * (Real.log (1 / r)) ^ β) ∧
        (∀ R > 0, ∀ A > 0, ¬ HasPhiLambda (fun x v => v ^ p + a x * v ^ q) ⊤
          ((n : ℝ) * (q - p) / (e + p - q)) R
          (fun r => (Real.log (1 / r)) ^ (-β / (q - p))) A)) :=
  ⟨fun hpq hK0 hK1 ha hR hz => rem1_1_doublePhase_counterexample_A hpq hK0 hK1 ha hR hz,
    fun hp hpq hqpe he1 hβ hK => rem1_1_doublePhase_counterexample_borderline hp hpq hqpe he1 hβ hK⟩

/-- The `(A1-s_*)` generalized Orlicz condition from Benyaiche–Harjulehto–Hästö–Karppinen. -/
def HasA1sStar (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (sStar R A : ℝ) : Prop :=
  0 < sStar ∧ 0 < R ∧ 0 < A ∧ ∀ ⦃y z : EuclideanSpace ℝ (Fin n)⦄ ⦃r : ℝ⦄, 0 < r → r < R →
    ball y r ⊆ ball z R → ball z R ⊆ (Ω : Set _) → ∀ ⦃v : ℝ⦄, r ^ ((n : ℝ) / sStar) ≤ v →
      v ≤ 1 → BddAbove ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
        BddBelow ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
        phiSup Φ (ball y r) (v / r ^ ((n : ℝ) / sStar)) ≤
          A * phiInf Φ (ball y r) (v / r ^ ((n : ℝ) / sStar))
theorem hasA1sStar_def : @HasA1sStar n = fun Φ (Ω : Opens (EuclideanSpace ℝ (Fin n))) sStar R A =>
    0 < sStar ∧ 0 < R ∧ 0 < A ∧ ∀ ⦃y z : EuclideanSpace ℝ (Fin n)⦄ ⦃r : ℝ⦄, 0 < r → r < R →
      ball y r ⊆ ball z R → ball z R ⊆ (Ω : Set _) → ∀ ⦃v : ℝ⦄, r ^ ((n : ℝ) / sStar) ≤ v →
        v ≤ 1 → BddAbove ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
          BddBelow ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
          phiSup Φ (ball y r) (v / r ^ ((n : ℝ) / sStar)) ≤
            A * phiInf Φ (ball y r) (v / r ^ ((n : ℝ) / sStar)) := by rfl
@[simp] theorem hasA1sStar_iff (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (sStar R A : ℝ) : HasA1sStar Φ Ω sStar R A ↔
    0 < sStar ∧ 0 < R ∧ 0 < A ∧ ∀ ⦃y z : EuclideanSpace ℝ (Fin n)⦄ ⦃r : ℝ⦄, 0 < r → r < R →
      ball y r ⊆ ball z R → ball z R ⊆ (Ω : Set _) → ∀ ⦃v : ℝ⦄, r ^ ((n : ℝ) / sStar) ≤ v →
        v ≤ 1 → BddAbove ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
          BddBelow ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ∧
          sSup ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) ≤
            A * sInf ((fun x => Φ x (v / r ^ ((n : ℝ) / sStar))) '' ball y r) := by
  simp only [hasA1sStar_def, phiSup_apply, phiInf_apply]

/-- Remark 1.2: when `λ ≡ 1`, `(Φ_λ)` coincides with `(A1-s_*)` for `s_* = n * s / (n + s)`. -/
theorem rem1_2_const_one [NeZero n] (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {s R A : ℝ} (hs : 0 < s) :
    HasPhiLambda Φ Ω s R (fun _ => 1) A ↔ HasA1sStar Φ Ω ((n : ℝ) * s / ((n : ℝ) + s)) R A := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hexp : 1 + (n : ℝ) / s = (n : ℝ) / ((n : ℝ) * s / ((n : ℝ) + s)) := by
    field_simp [hn.ne', hs.ne']; ring
  constructor
  · intro h; refine ⟨by positivity, h.hR, h.hA, fun y z r hr0 hrR hyz hzΩ v hlo hhi => ?_⟩
    rw [← hexp] at hlo ⊢
    have hlo' : r ^ (1 + (n : ℝ) / s) ≤ (1 : ℝ) * v := by rwa [one_mul]
    have hhi' : (1 : ℝ) * v ≤ 1 := by rwa [one_mul]
    exact ⟨by simpa using h.bddAbove_ball hr0 hrR hyz hzΩ hlo' hhi',
      by simpa using h.bddBelow_ball hr0 hrR hyz hzΩ hlo' hhi',
      by simpa using h.phiSup_le_mul_phiInf hr0 hrR hyz hzΩ hlo' hhi'⟩
  · rintro ⟨_, hR, hA, hosc⟩
    refine ⟨hs, hR, hA, continuousOn_const, monotoneOn_const, fun _ _ => ⟨zero_lt_one, le_rfl⟩,
      fun y z r hr0 hrR hyz hzΩ v hlo hhi x₁ hx₁ x₂ hx₂ => ?_⟩
    rw [one_mul] at hlo hhi ⊢; rw [hexp] at hlo ⊢
    obtain ⟨hb_a, hb_b, hsup⟩ := hosc hr0 hrR hyz hzΩ hlo hhi
    exact (le_phiSup hb_a hx₁).trans (hsup.trans
      (mul_le_mul_of_nonneg_left (phiInf_le hb_b hx₂) hA.le))

/-- Inverse direction of Remark 1.2 for `0 < s_* < n`. -/
theorem rem1_2_const_one_symm [NeZero n] (Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) {sStar R A : ℝ}
    (hsStar0 : 0 < sStar) (hsStarn : sStar < n) :
    HasA1sStar Φ Ω sStar R A ↔
      HasPhiLambda Φ Ω ((n : ℝ) * sStar / ((n : ℝ) - sStar)) R (fun _ => 1) A := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hs_p : 0 < (n : ℝ) * sStar / ((n : ℝ) - sStar) :=
    div_pos (mul_pos hn hsStar0) (sub_pos.mpr hsStarn)
  have hs_eq : (n : ℝ) * ((n : ℝ) * sStar / ((n : ℝ) - sStar)) /
      ((n : ℝ) + (n : ℝ) * sStar / ((n : ℝ) - sStar)) = sStar := by
    field_simp [hn.ne', (sub_pos.mpr hsStarn).ne']; ring
  rw [rem1_2_const_one Φ Ω hs_p, hs_eq]
end Remarks

end Papers.arxiv_2304_04499
