module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.TietzeExtension
public import Papers.arxiv_2306_14224.AveragePoisson

/-!
# Continuous Stationary Policy Approximation (`Proposition 1`)

Formalization of Proposition `\ref{prop1}` of Łukasz Stettner, *Long run stochastic control
problems with general discounting* (`arXiv:2306.14224`, Section 2).

## Main declarations

- `Papers.«arxiv-2306.14224».exists_continuous_approx_ae_of_polish_tietze`:
  Lusin–Tietze–Borel–Cantelli $\eta$-a.e. pointwise approximation of any Borel measurable policy
  $u : E \to U$ by continuous policies $u_k \in C(E, U)$.
- `Papers.«arxiv-2306.14224».tendsto_stationaryStepIter_ae_of_satisfiesA3`: inductive convergence
  `\eqref{impconv}` of $m$-step transition expectations $P_m^{u_k(x)} f_k(x) \to P_m^{u(x)} f(x)$
  for $\eta$-a.e. $x \in E$ under `(A.3)`.
- `Papers.«arxiv-2306.14224».prop1`: under `(A.3)` and `[TietzeExtension U]`,
  $\lambda = \sup_{u \in C(E, U)} \lambda^u$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
333–376, Equations `\eqref{impconv}`–`\eqref{mainconv}`). In Proposition `\ref{prop1}` (`Ge.tex`,
line 335), the source assumes only that `U` is compact without the Tietze extension property
`[TietzeExtension U]` needed to extend continuous restrictions from compact subsets $K \subset E$
to $C(E, U)$. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

universe u v

section ContinuousApproximation

/-- Single-level finite-ball-cover Lusin–Tietze approximation on a Polish space `E` with
compact metric Tietze-extension control space `U`. -/
lemma exists_compact_piecewise_tietze_of_polish {E : Type u} {U : Type v}
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [TietzeExtension.{u, v} U]
    (η : Measure E) [IsProbabilityMeasure η] (u : E → U) (hu : Measurable u)
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) :
    ∃ K : Set E, IsCompact K ∧ η Kᶜ < ε ∧
      ∃ g : C(E, U), ∀ x ∈ K, dist (g x) (u x) < r := by
  obtain ⟨t_set, _, ht_fin, ht_cov_set⟩ := isCompact_univ.elim_finite_subcover_image
    (c := fun c : U ↦ Metric.ball c (r / 2))
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion₂.mpr ⟨y, Set.mem_univ y, Metric.mem_ball_self (by positivity)⟩)
  let t : Finset U := ht_fin.toFinset
  have ht_cov : Set.univ ⊆ ⋃ c ∈ t, Metric.ball c (r / 2) := by
    simpa [t] using ht_cov_set
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmem : Classical.arbitrary U ∈ (Set.univ : Set U) := Set.mem_univ _
    have hsub := ht_cov hmem
    simp [hemp] at hsub
  let n : ℕ := t.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ht_ne
  let enum : Fin n ≃ t := (Finset.equivFin t).symm
  let center : Fin n → U := fun j ↦ (enum j).1
  have hcov_fin : ∀ y : U, ∃ j : Fin n, y ∈ Metric.ball (center j) (r / 2) := by
    intro y
    have hy : y ∈ ⋃ c ∈ t, Metric.ball c (r / 2) := ht_cov (Set.mem_univ y)
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨c, hct, hyc⟩ := hy
    refine ⟨enum.symm ⟨c, hct⟩, ?_⟩
    simpa [center] using hyc
  let A : Fin n → Set E := fun j ↦ u ⁻¹' Metric.ball (center j) (r / 2)
  have hA_meas : ∀ j : Fin n, MeasurableSet (A j) := fun j ↦
    hu Metric.isOpen_ball.measurableSet
  let B : Fin n → Set E := fun j ↦ A j \ ⋃ i < j, A i
  have hB_meas : ∀ j : Fin n, MeasurableSet (B j) := fun j ↦
    (hA_meas j).diff (MeasurableSet.biUnion (Set.to_countable _) fun i _ ↦ hA_meas i)
  have hB_disj : Pairwise (Disjoint on B) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  have huniv_B : (⋃ j : Fin n, B j) = Set.univ := by
    classical
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j₀, hj₀⟩ := hcov_fin (u x)
    have hex_nat : ∃ m : ℕ, ∃ hm : m < n, x ∈ A ⟨m, hm⟩ := ⟨j₀.1, j₀.2, hj₀⟩
    let m_min := Nat.find hex_nat
    obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hex_nat
    refine Set.mem_iUnion.mpr ⟨⟨m_min, hm_lt⟩, hm_mem, ?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨i, hilt, hxi⟩
    exact Nat.find_min hex_nat hilt ⟨i.2, hxi⟩
  let δ : ℝ≥0∞ := ε / (2 * n)
  have hδ0 : δ ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hε, ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top n)⟩
  have hK_j : ∀ j : Fin n, ∃ Kj : Set E, Kj ⊆ B j ∧ IsCompact Kj ∧ η (B j) < η Kj + δ :=
    fun j ↦ (hB_meas j).exists_isCompact_lt_add (measure_ne_top η (B j)) hδ0
  choose Kj hKj_sub hKj_comp hKj_lt using hK_j
  let K : Set E := ⋃ j : Fin n, Kj j
  have hK_comp : IsCompact K := isCompact_iUnion hKj_comp
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hKj_disj : Pairwise (Disjoint on Kj) := fun i j hij ↦
    (hB_disj hij).mono (hKj_sub i) (hKj_sub j)
  have hηKc : η Kᶜ < ε := by
    have hsub_compl : Kᶜ ⊆ ⋃ j : Fin n, (B j \ Kj j) := by
      intro x hx
      have hxU : x ∈ ⋃ j : Fin n, B j := huniv_B.symm ▸ Set.mem_univ x
      rw [Set.mem_iUnion] at hxU ⊢
      obtain ⟨j, hxj⟩ := hxU
      refine ⟨j, hxj, fun hxKj ↦ hx (Set.mem_iUnion.mpr ⟨j, hxKj⟩)⟩
    have hdiff_lt : ∀ j : Fin n, η (B j \ Kj j) ≤ δ := by
      intro j
      have hmeas_Kj : MeasurableSet (Kj j) := (hKj_comp j).isClosed.measurableSet
      have heq : η (B j) = η (B j \ Kj j) + η (B j ∩ Kj j) :=
        (measure_sdiff_add_inter (B j) hmeas_Kj).symm
      rw [Set.inter_eq_right.mpr (hKj_sub j), add_comm] at heq
      have hlt := hKj_lt j
      rw [heq] at hlt
      exact (ENNReal.add_lt_add_iff_left (measure_ne_top η (Kj j))).mp hlt |>.le
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hsum_eq : ∑ _j : Fin n, δ = ε / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [δ]
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
        mul_comm (2 : ℝ≥0∞)⁻¹ (n : ℝ≥0∞)⁻¹, ← mul_assoc, mul_right_comm (n : ℝ≥0∞) ε _,
        ← mul_assoc (n : ℝ≥0∞) (n : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹,
        ENNReal.mul_inv_cancel hn0 hntop, one_mul, mul_comm, ← div_eq_mul_inv]
    calc
      η Kᶜ ≤ η (⋃ j : Fin n, (B j \ Kj j)) := measure_mono hsub_compl
      _ ≤ ∑ j : Fin n, η (B j \ Kj j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ ↦ hdiff_lt j
      _ = ε / 2 := hsum_eq
      _ < ε := ENNReal.half_lt_self hε hε_top
  let pickIdx : E → Fin n := fun x ↦
    @dite _ (∃ j : Fin n, x ∈ Kj j) (Classical.propDecidable _)
      (fun hx ↦ hx.choose) (fun _ ↦ ⟨0, hn_pos⟩)
  have hpick_mem : ∀ {x : E} {j : Fin n}, x ∈ Kj j → pickIdx x = j := by
    intro x j hxj
    have hex : ∃ i : Fin n, x ∈ Kj i := ⟨j, hxj⟩
    have hval : pickIdx x = hex.choose := by
      dsimp only [pickIdx]
      split_ifs
      rfl
    rw [hval]
    by_contra hne
    exact Set.disjoint_left.mp (hKj_disj hne) hex.choose_spec hxj
  let vK : K → U := fun x ↦ center (pickIdx x.1)
  have hvK_cont : Continuous vK := by
    classical
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre_eq : vK ⁻¹' s =
        Subtype.val ⁻¹' (⋃ j ∈ (Finset.univ.filter fun j : Fin n ↦ center j ∈ s), Kj j) := by
      ext ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      simp only [Set.mem_preimage, vK, hpick_mem hxj, Set.mem_iUnion, Finset.mem_filter]
      refine ⟨fun hcs ↦ ⟨j, ⟨Finset.mem_univ j, hcs⟩, hxj⟩, ?_⟩
      rintro ⟨i, ⟨_, his⟩, hxi⟩
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hKj_disj hne) hxi hxj
      exact hij ▸ his
    rw [hpre_eq]
    refine (isClosed_biUnion_finset fun j _ ↦ (hKj_comp j).isClosed).preimage
      continuous_subtype_val
  let fK : C(K, U) := ⟨vK, hvK_cont⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK_closed
  refine ⟨K, hK_comp, hηKc, g, fun x hx ↦ ?_⟩
  rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
  have hgx : g x = vK ⟨x, hx⟩ := congrArg (fun h : C(K, U) ↦ h ⟨x, hx⟩) hg
  rw [hgx]
  simp only [vK, hpick_mem hxj]
  have hmemA : x ∈ A j := (hKj_sub j hxj).1
  rw [dist_comm]
  exact (Metric.mem_ball.mp hmemA).trans (half_lt_self hr)

/-- **Lusin–Tietze–Borel–Cantelli policy approximation**: on a Polish state space `E` equipped
with a Borel probability measure `η`, any Borel measurable policy `u : E → U` into a compact
metric Tietze-extension space `U` is the `η`-a.e. pointwise limit of a sequence of continuous
policies `u_k : C(E, U)`. -/
lemma exists_continuous_approx_ae_of_polish_tietze {E : Type u} {U : Type v}
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [TietzeExtension.{u, v} U]
    (η : Measure E) [IsProbabilityMeasure η] (u : E → U) (hu : Measurable u) :
    ∃ u_seq : ℕ → C(E, U), ∀ᵐ x ∂η, Tendsto (fun k ↦ u_seq k x) atTop (𝓝 (u x)) := by
  have hK : ∀ k : ℕ, ∃ K : Set E, IsCompact K ∧ η Kᶜ < (ENNReal.ofReal (1 / 2 : ℝ)) ^ (k + 1) ∧
      ∃ g : C(E, U), ∀ x ∈ K, dist (g x) (u x) < 1 / ((k : ℝ) + 1) := fun k ↦
    exists_compact_piecewise_tietze_of_polish η u hu (by positivity)
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  choose K _ hηKc u_seq hu_dist_K using hK
  have hsum_ne_top : (∑' k : ℕ, η (K k)ᶜ) ≠ ∞ := by
    have hle_geom : (∑' k : ℕ, η (K k)ᶜ) ≤
        ∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ (k + 1) :=
      tsum_le_tsum fun k ↦ (hηKc k).le
    have hgeom_lt : (∑' k : ℕ, (ENNReal.ofReal (1 / 2 : ℝ)) ^ (k + 1)) < ∞ := by
      have hr : ENNReal.ofReal (1 / 2 : ℝ) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
      have hpow : (fun k : ℕ ↦ (ENNReal.ofReal (1 / 2 : ℝ)) ^ (k + 1)) =
          fun k ↦ (ENNReal.ofReal (1 / 2 : ℝ)) ^ k * ENNReal.ofReal (1 / 2 : ℝ) := by
        ext k; exact pow_succ _ k
      rw [hpow, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr))
        ENNReal.ofReal_lt_top
    exact ne_top_of_le_ne_top hgeom_lt.ne hle_geom
  refine ⟨u_seq, ?_⟩
  filter_upwards [ae_eventually_notMem hsum_ne_top] with x hx
  rw [Filter.eventually_atTop] at hx
  obtain ⟨N, hN⟩ := hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N M, fun k hk ↦ ?_⟩
  have hxK : x ∈ K k := Set.not_notMem.mp (hN k (le_trans (le_max_left N M) hk))
  have hkM : (M : ℝ) ≤ k := Nat.cast_le.mpr (le_trans (le_max_right N M) hk)
  have hk1 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    nlinarith
  exact (hu_dist_K k x hxK).trans hk1

/-- Helper for `\eqref{impconv}` and `\eqref{mainconv}` under `(A.3)`: recursive $m$-step
transition expectation along a stationary measurable policy $u : E \to U$. -/
def stationaryStepIter {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (u : E → U) : ℕ → (E → ℝ) → E → ℝ
  | 0, f, x => f x
  | m + 1, f, x => ∫ y, stationaryStepIter P u m f y ∂P (x, u x)

@[simp]
lemma stationaryStepIter_zero {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (u : E → U) (f : E → ℝ) (x : E) :
    stationaryStepIter P u 0 f x = f x := rfl

@[simp]
lemma stationaryStepIter_succ {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (u : E → U) (m : ℕ) (f : E → ℝ) (x : E) :
    stationaryStepIter P u (m + 1) f x = ∫ y, stationaryStepIter P u m f y ∂P (x, u x) := rfl

lemma stationaryStepIter_succ_right {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) (u : E → U) (m : ℕ) (f : E → ℝ) (x : E) :
    stationaryStepIter P u m (stationaryStepIter P u 1 f) x =
      stationaryStepIter P u (m + 1) f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [stationaryStepIter]
    congr 1 with y
    exact ih y

lemma stationaryStepIter_measurable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (u : E → U) (hu : Measurable u) :
    ∀ (m : ℕ) {f : E → ℝ}, Measurable f → Measurable (stationaryStepIter P u m f)
  | 0, _, hf => hf
  | m + 1, _, hf =>
    ((stationaryStepIter_measurable P u hu m hf).stronglyMeasurable.integral_kernel.measurable).comp
      (measurable_id.prodMk hu)

lemma stationaryStepIter_abs_le {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (u : E → U) (hu : Measurable u) :
    ∀ (m : ℕ) {f : E → ℝ} {C : ℝ}, Measurable f → 0 ≤ C → (∀ y, |f y| ≤ C) →
      ∀ x, |stationaryStepIter P u m f x| ≤ C
  | 0, _, _, _, _, hf, x => hf x
  | m + 1, f, C, hfm, hC, hf, x => by
    have hint_m : Integrable (stationaryStepIter P u m f) (P (x, u x)) :=
      Integrable.of_bound (stationaryStepIter_measurable P u hu m hfm).aestronglyMeasurable C
        (ae_of_all _ fun y ↦ stationaryStepIter_abs_le P u hu m hfm hC hf y)
    exact (abs_integral_le_integral_abs).trans
      ((integral_mono hint_m.abs (integrable_const C)
        (fun y ↦ stationaryStepIter_abs_le P u hu m hfm hC hf y)).trans (by simp))

/-- Under `(A.3)`, the $m$-step transition expectation $P_m^{u_k(x)} f_k(x)$ converges to
$P_m^{u(x)} f(x)$ for $\eta$-a.e. $x \in E$ whenever $u_k \to u$ and $f_k \to f$ $\eta$-a.e. with
uniform bound $|f_k(y)| \le C_f$ (`\eqref{impconv}`). -/
lemma tendsto_stationaryStepIter_ae_of_satisfiesA3 {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace U] [MeasurableSpace U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    (u_seq : ℕ → E → U) (hu_seq : ∀ k, Measurable (u_seq k))
    (u : E → U) (hu : Measurable u)
    (hu_ae : ∀ᵐ x ∂η, Tendsto (fun k ↦ u_seq k x) atTop (𝓝 (u x)))
    (f_seq : ℕ → E → ℝ) (hf_seq_meas : ∀ k, Measurable (f_seq k))
    (f : E → ℝ) (hf_meas : Measurable f)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hf_bd : ∀ k y, |f_seq k y| ≤ Cf)
    (hf_ae : ∀ᵐ y ∂η, Tendsto (fun k ↦ f_seq k y) atTop (𝓝 (f y))) :
    ∀ m : ℕ, ∀ᵐ x ∂η,
      Tendsto (fun k ↦ stationaryStepIter P (u_seq k) m (f_seq k) x)
        atTop (𝓝 (stationaryStepIter P u m f x)) := by
  have := hA3.isProb
  have hP_dens : ∀ (q : E × U) {g : E → ℝ}, Measurable g →
      ∫ y, g y ∂P q = ∫ y, p q y * g y ∂η := by
    intro q g _
    have hwith : P q = η.withDensity (fun y ↦ ENNReal.ofReal (p q y)) := by
      ext B hB
      rw [hA3.kernel_eq q B hB, withDensity_apply _ hB]
    rw [hwith, integral_withDensity_eq_integral_toReal_smul
      (hA3.measurable_density.of_uncurry_left.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hp0 : 0 ≤ p q y := (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower q y)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal hp0]
  have hstep_pt : ∀ (g_seq : ℕ → E → ℝ) (hg_meas : ∀ k, Measurable (g_seq k))
      (g : E → ℝ) (hgm : Measurable g) (hg_bd : ∀ k y, |g_seq k y| ≤ Cf)
      (hg_ae : ∀ᵐ y ∂η, Tendsto (fun k ↦ g_seq k y) atTop (𝓝 (g y)))
      (x : E) (a_seq : ℕ → U) (a : U) (ha : Tendsto a_seq atTop (𝓝 a)),
      Tendsto (fun k ↦ ∫ y, g_seq k y ∂P (x, a_seq k)) atTop (𝓝 (∫ y, g y ∂P (x, a))) := by
    intro g_seq hg_meas g hgm hg_bd hg_ae x a_seq a ha
    have heq_seq : ∀ k : ℕ, ∫ y, g_seq k y ∂P (x, a_seq k) = ∫ y, p (x, a_seq k) y * g_seq k y ∂η :=
      fun k ↦ hP_dens (x, a_seq k) (hg_meas k)
    simp_rw [heq_seq]
    rw [hP_dens (x, a) hgm]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * Cf)
      (fun k ↦ (hA3.measurable_density.of_uncurry_left.mul (hg_meas k)).aestronglyMeasurable)
      (integrable_const (M * Cf))
      (fun k ↦ ae_of_all _ fun y ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have hp0 : 0 ≤ p (x, a_seq k) y :=
        (div_nonneg zero_le_one hA3.M_pos.le).trans (hA3.density_lower (x, a_seq k) y)
      exact mul_le_mul ((abs_of_nonneg hp0).trans_le (hA3.density_upper (x, a_seq k) y))
        (hg_bd k y) (abs_nonneg _) hA3.M_pos.le
    · filter_upwards [hg_ae] with y hy
      have hp_cont : Tendsto (fun k ↦ p (x, a_seq k) y) atTop (𝓝 (p (x, a) y)) := by
        refine ((hA3.continuous_density y).tendsto (x, a)).comp ?_
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk ha
      exact hp_cont.mul hy
  intro m
  induction m with
  | zero => exact hf_ae
  | succ m ih =>
    filter_upwards [hu_ae] with x hx
    exact hstep_pt
      (fun k ↦ stationaryStepIter P (u_seq k) m (f_seq k))
      (fun k ↦ stationaryStepIter_measurable P (u_seq k) (hu_seq k) m (hf_seq_meas k))
      (stationaryStepIter P u m f)
      (stationaryStepIter_measurable P u hu m hf_meas)
      (fun k y ↦ stationaryStepIter_abs_le P (u_seq k) (hu_seq k) m (hf_seq_meas k) hCf0
        (hf_bd k) y)
      ih x (fun k ↦ u_seq k x) (u x) hx

/-- Along a stationary Markov policy `u`, the expectation of `c(X_m, u(X_m))` under
`trajMeasure` equals the $m$-step iterated kernel expectation
`stationaryStepIter P u m (fun y ↦ c (y, u y)) x`. -/
lemma integral_trajMeasure_stationaryStepIter {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P] (c : (E × U) →ᵇ ℝ)
    (u : E → U) (hu : Measurable u) (x : E) :
    ∀ m : ℕ,
      ∫ ω, c (ω m) ∂trajMeasure P x (AdmissibleStrategy.ofStationary u hu) =
        stationaryStepIter P u m (fun y ↦ c (y, u y)) x := by
  let V := AdmissibleStrategy.ofStationary u hu
  let μ := trajMeasure P x V
  let g : E → ℝ := fun y ↦ c (y, u y)
  have hg_meas : Measurable g := c.continuous.measurable.comp (measurable_id.prodMk hu)
  have hg_bd : ∀ y : E, |g y| ≤ ‖c‖ := fun y ↦ c.norm_coe_le_norm (y, u y)
  have hgen : ∀ (m : ℕ) {f : E → ℝ}, Measurable f → (∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ y, |f y| ≤ Cf) →
      ∫ ω, f (ω m).1 ∂μ = stationaryStepIter P u m f x := by
    intro m
    induction m with
    | zero =>
      intro f hf _
      exact integral_trajMeasure_state_zero P x V hf
    | succ m ih =>
      intro f hf ⟨Cf, hCf0, hCf⟩
      have hstep1_meas : Measurable (stationaryStepIter P u 1 f) :=
        stationaryStepIter_measurable P u hu 1 hf
      have hstep1_bd : ∀ y, |stationaryStepIter P u 1 f y| ≤ Cf :=
        stationaryStepIter_abs_le P u hu 1 hf hCf0 hCf
      have hae_act := trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) m
      have hae_eq : ∀ᵐ ω ∂μ, ∫ y, f y ∂P (ω m) = stationaryStepIter P u 1 f (ω m).1 := by
        filter_upwards [hae_act] with ω hact
        have hq : ω m = ((ω m).1, u (ω m).1) := Prod.ext rfl hact
        rw [hq]
        rfl
      have htower := integral_trajMeasure_mul_state P x V m
        (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num) hf hCf
      simp only [one_mul] at htower
      rw [htower, integral_congr_ae hae_eq,
        ih hstep1_meas ⟨Cf, hCf0, hstep1_bd⟩, stationaryStepIter_succ_right]
  intro m
  have hae_act := trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u) (fun _ ↦ hu) m
  have hae_c : ∀ᵐ ω ∂μ, c (ω m) = g (ω m).1 := by
    filter_upwards [hae_act] with ω hact
    have hq : ω m = ((ω m).1, u (ω m).1) := Prod.ext rfl hact
    rw [hq]
  rw [integral_congr_ae hae_c]
  exact hgen m hg_meas ⟨‖c‖, norm_nonneg c, hg_bd⟩

/-- **Proposition 1** (`Ge.tex`, `\label{prop1}`): Under `(A.3)` on a Polish state space `E` and
a compact metric control space `U` with the Tietze extension property (`[TietzeExtension U]`),
the optimal long-run average value $\lambda$ equals the supremum over continuous stationary
Markov controls $u \in C(E, U)$:
$$\lambda = \sup_{u \in C(E, U)} \lambda^u.$$ -/
theorem prop1 {E : Type u} {U : Type v}
    [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [TietzeExtension.{u, v} U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {η : Measure E} {p : (E × U) → E → ℝ} {M : ℝ} (hA3 : SatisfiesA3 P η p M)
    (c : (E × U) →ᵇ ℝ) (x₀ : E) :
    avgValue P c x₀ =
      ⨆ u : C(E, U), avgReward P c x₀
        (AdmissibleStrategy.ofStationary u u.continuous.measurable) := by
  have := hA3.isProb
  have : Nonempty C(E, U) := ⟨⟨fun _ ↦ Classical.arbitrary U, continuous_const⟩⟩
  have hA1 := hA3.satisfiesA1
  have hA2 := hA3.satisfiesA2
  obtain ⟨_, lam, u_hat, hu_hat, _, _, _, hcor1_val⟩ := cor1 hA1 hA2 c
  have hval_x₀ : avgValue P c x₀ = lam := (hcor1_val x₀).1
  rw [hval_x₀]
  have hle_lam : ∀ u : C(E, U),
      avgReward P c x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable) ≤ lam := by
    intro u
    rw [← hval_x₀, avgValue_def]
    have hbdd : BddAbove (Set.range fun V : AdmissibleStrategy E U ↦ avgReward P c x₀ V) := by
      refine ⟨‖c‖, ?_⟩
      rintro _ ⟨V, rfl⟩
      dsimp only
      rw [avgReward_def, avgDiscountedReward_def]
      have h_upper : ∀ᶠ n : ℕ in atTop,
          (discountPartialSum (fun _ : ℕ ↦ (1 : ℝ)) 0 n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j) ∂trajMeasure P x₀ V ≤ ‖c‖ :=
        eventually_atTop.mpr ⟨0, fun n _ ↦
          (abs_le.mp (abs_normalized_avgDiscountedReward_le isGeneralDiscount_const_one c 0
            x₀ V n)).2⟩
      have h_lower : IsBoundedUnder (· ≥ ·) atTop
          (fun n : ℕ ↦ (discountPartialSum (fun _ : ℕ ↦ (1 : ℝ)) 0 n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j) ∂trajMeasure P x₀ V) :=
        ⟨-‖c‖, eventually_atTop.mpr ⟨0, fun n _ ↦
          (abs_le.mp (abs_normalized_avgDiscountedReward_le isGeneralDiscount_const_one c 0
            x₀ V n)).1⟩⟩
      exact liminf_le_of_frequently_le h_upper.frequently h_lower
    exact le_ciSup hbdd (AdmissibleStrategy.ofStationary u u.continuous.measurable)
  have hbdd_cont : BddAbove (Set.range fun u : C(E, U) ↦
      avgReward P c x₀ (AdmissibleStrategy.ofStationary u u.continuous.measurable)) :=
    ⟨lam, by rintro _ ⟨u, rfl⟩; exact hle_lam u⟩
  refine le_antisymm ?_ (ciSup_le hle_lam)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u_seq, hu_ae⟩ := exists_continuous_approx_ae_of_polish_tietze η u_hat hu_hat
  let g_seq : ℕ → E → ℝ := fun k y ↦ c (y, u_seq k y)
  let g : E → ℝ := fun y ↦ c (y, u_hat y)
  have hg_ae : ∀ᵐ y ∂η, Tendsto (fun k ↦ g_seq k y) atTop (𝓝 (g y)) := by
    filter_upwards [hu_ae] with y hy
    refine (c.continuous.tendsto (y, u_hat y)).comp ?_
    rw [nhds_prod_eq]
    exact (tendsto_const_nhds (x := y)).prodMk hy
  have hall_m_ae : ∀ᵐ x ∂η, ∀ m : ℕ,
      Tendsto (fun k ↦ stationaryStepIter P (u_seq k) m (g_seq k) x)
        atTop (𝓝 (stationaryStepIter P u_hat m g x)) :=
    ae_all_iff.mpr (tendsto_stationaryStepIter_ae_of_satisfiesA3 hA3
      (fun k ↦ u_seq k) (fun k ↦ (u_seq k).continuous.measurable) u_hat hu_hat hu_ae
      g_seq (fun k ↦ c.continuous.measurable.comp
        (measurable_id.prodMk (u_seq k).continuous.measurable))
      g (c.continuous.measurable.comp (measurable_id.prodMk hu_hat))
      (norm_nonneg c) (fun k y ↦ c.norm_coe_le_norm (y, u_seq k y)) hg_ae)
  obtain ⟨x₁, hx₁⟩ := hall_m_ae.exists
  obtain ⟨w_u, lam_u, hspan_u, hpois_u, hval_u⟩ := cor3 hA1 c u_hat hu_hat
  have hlam_u_eq : lam_u = lam := by
    rw [← (hval_u x₀).1, ← (hcor1_val x₀).2, hval_x₀]
  have h1m : 0 < 1 - ProbabilityTheory.dobrushinCoeff P := sub_pos.mpr hA1.lt_one
  let R : ℝ := rawSpan c / (1 - ProbabilityTheory.dobrushinCoeff P)
  have hR0 : 0 ≤ R := div_nonneg
    (rawSpan_nonneg c.isBounded_range.bddAbove c.isBounded_range.bddBelow) h1m.le
  obtain ⟨N, hN⟩ :=
    tendsto_const_mul_inv_of_tendsto_atTop tendsto_natCast_atTop_atTop (2 * R)
    |>.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    |> eventually_atTop.mp
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn1)
  have _hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have h_err_n : (2 * R) * (n : ℝ)⁻¹ < ε / 2 := by
    have hb := hN n hnN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hnpos.le))] at hb
    exact hb
  have hsum_tendsto : Tendsto (fun k ↦ ∑ m ∈ Finset.range n,
      (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
        ∫ ω, c (ω m) ∂trajMeasure P x₁
          (AdmissibleStrategy.ofStationary (u_seq k) (u_seq k).continuous.measurable)))
      atTop (𝓝 0) := by
    induction n with
    | zero => simp
    | succ r ih =>
      rw [← add_zero (0 : ℝ)]
      simp_rw [Finset.sum_range_succ]
      refine ih.add ?_
      rw [integral_trajMeasure_stationaryStepIter P c u_hat hu_hat x₁ r]
      simp_rw [integral_trajMeasure_stationaryStepIter P c (u_seq _)
        (u_seq _).continuous.measurable x₁ r]
      have hlim_r : Tendsto (fun k ↦ stationaryStepIter P (u_seq k) r (g_seq k) x₁)
          atTop (𝓝 (stationaryStepIter P u_hat r g x₁)) := hx₁ r
      simpa only [sub_self] using
        (tendsto_const_nhds (x := stationaryStepIter P u_hat r g x₁)).sub hlim_r
  obtain ⟨K, hK⟩ := (hsum_tendsto.eventually
    (Metric.ball_mem_nhds 0 (mul_pos hnpos (half_pos hε)))) |> eventually_atTop.mp
  let uK := u_seq K
  obtain ⟨w_k, lam_k, hspan_k, hpois_k, hval_k⟩ := cor3 hA1 c uK uK.continuous.measurable
  have htele_diff : |lam - lam_k| ≤ ε := by
    rw [← hlam_u_eq]
    let m_u : ℝ := ⨅ y : E, w_u y
    let m_k : ℝ := ⨅ y : E, w_k y
    have hw_u_bd : ∀ y : E, 0 ≤ w_u y - m_u ∧ w_u y - m_u ≤ R := by
      intro y
      have hsup := le_ciSup w_u.bddAbove_range y
      have hsp : (⨆ z, w_u z) - m_u ≤ R := hspan_u
      exact ⟨sub_nonneg.mpr (ciInf_le w_u.bddBelow_range y), by linarith⟩
    have hw_k_bd : ∀ y : E, 0 ≤ w_k y - m_k ∧ w_k y - m_k ≤ R := by
      intro y
      have hsup := le_ciSup w_k.bddAbove_range y
      have hsp : (⨆ z, w_k z) - m_k ≤ R := hspan_k
      exact ⟨sub_nonneg.mpr (ciInf_le w_k.bddBelow_range y), by linarith⟩
    have hsub_u_fn : ((w_u - BoundedMeasurable.const E m_u : BoundedMeasurable E) : E → ℝ) =
        fun z ↦ w_u z - m_u := by ext z; simp
    have hsub_k_fn : ((w_k - BoundedMeasurable.const E m_k : BoundedMeasurable E) : E → ℝ) =
        fun z ↦ w_k z - m_k := by ext z; simp
    have htele_u := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ 1) (fun _ ↦ lam_u)
      (fun _ ↦ w_u - BoundedMeasurable.const E m_u)
      (fun _ ↦ (w_u - BoundedMeasurable.const E m_u).measurable_toFun)
      (fun _ y ↦ by
        have h := hw_u_bd y
        simp only [Pi.sub_apply, BoundedMeasurable.const_apply]
        rw [abs_of_nonneg h.1]
        exact h.2)
      0 n (fun _ ↦ u_hat) (fun _ ↦ hu_hat)
      (fun _ _ y ↦ by
        have hint : ∫ z, (w_u.toFun - (BoundedMeasurable.const E m_u).toFun) z ∂P (y, u_hat y) =
            (∫ z, w_u z ∂P (y, u_hat y)) - m_u := by
          simp only [Pi.sub_apply, BoundedMeasurable.const_apply]
          rw [integral_sub (f := fun z ↦ w_u z) (g := fun _ ↦ m_u)
            (w_u.integrable (P (y, u_hat y))) (integrable_const m_u), integral_const]
          simp [Measure.real, measure_univ]
        rw [hint]
        simp only [one_mul, Pi.sub_apply, BoundedMeasurable.const_apply]
        linarith [hpois_u y]) x₁
    have htele_k := integral_sum_weighted_reward_eq_ofMarkov (P := P) c (fun _ ↦ 1) (fun _ ↦ lam_k)
      (fun _ ↦ w_k - BoundedMeasurable.const E m_k)
      (fun _ ↦ (w_k - BoundedMeasurable.const E m_k).measurable_toFun)
      (fun _ y ↦ by
        have h := hw_k_bd y
        simp only [Pi.sub_apply, BoundedMeasurable.const_apply]
        rw [abs_of_nonneg h.1]
        exact h.2)
      0 n (fun _ ↦ uK) (fun _ ↦ uK.continuous.measurable)
      (fun _ _ y ↦ by
        have hint : ∫ z, (w_k.toFun - (BoundedMeasurable.const E m_k).toFun) z ∂P (y, uK y) =
            (∫ z, w_k z ∂P (y, uK y)) - m_k := by
          simp only [Pi.sub_apply, BoundedMeasurable.const_apply]
          rw [integral_sub (f := fun z ↦ w_k z) (g := fun _ ↦ m_k)
            (w_k.integrable (P (y, uK y))) (integrable_const m_k), integral_const]
          simp [Measure.real, measure_univ]
        rw [hint]
        simp only [one_mul, Pi.sub_apply, BoundedMeasurable.const_apply]
        linarith [hpois_k y]) x₁
    simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele_u htele_k
    have hint_sum_u :
        ∫ ω, ∑ j ∈ Finset.range n, c (ω j)
          ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat)) =
        ∑ m ∈ Finset.range n,
          ∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) := by
      have hm : ∀ j ∈ Finset.range n, Integrable (fun ω : ℕ → E × U ↦ c (ω j))
          (trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat))) :=
        fun j _ ↦ Integrable.of_bound
          (c.continuous.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
          ‖c‖ (ae_of_all _ fun ω ↦ c.norm_coe_le_norm (ω j))
      exact integral_finset_sum_real _ hm
    have hint_sum_k :
        ∫ ω, ∑ j ∈ Finset.range n, c (ω j)
          ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
            (fun _ ↦ uK.continuous.measurable)) =
        ∑ m ∈ Finset.range n,
          ∫ ω, c (ω m) ∂trajMeasure P x₁
            (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) := by
      have hm : ∀ j ∈ Finset.range n, Integrable (fun ω : ℕ → E × U ↦ c (ω j))
          (trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
            (fun _ ↦ uK.continuous.measurable))) :=
        fun j _ ↦ Integrable.of_bound
          (c.continuous.measurable.comp (measurable_pi_apply j)).aestronglyMeasurable
          ‖c‖ (ae_of_all _ fun ω ↦ c.norm_coe_le_norm (ω j))
      exact integral_finset_sum_real _ hm
    have hK_bd := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at hK_bd
    have h0_u := hw_u_bd x₁
    have h0_k := hw_k_bd x₁
    have hn_u : 0 ≤ ∫ ω, (w_u - BoundedMeasurable.const E m_u) (ω n).1
        ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat)) ∧
        ∫ ω, (w_u - BoundedMeasurable.const E m_u) (ω n).1
          ∂trajMeasure P x₁
            (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat)) ≤ R := by
      have hm : Measurable (fun ω : ℕ → E × U ↦ (w_u - BoundedMeasurable.const E m_u) (ω n).1) :=
        (w_u - BoundedMeasurable.const E m_u).measurable_toFun.comp (measurable_pi_apply n).fst
      have hint_n : Integrable (fun ω : ℕ → E × U ↦ (w_u - BoundedMeasurable.const E m_u) (ω n).1)
          (trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat))) :=
        Integrable.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω ↦ by
          have h := hw_u_bd (ω n).1
          rw [hsub_u_fn, Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2)
      refine ⟨integral_nonneg fun ω ↦ (hw_u_bd (ω n).1).1, ?_⟩
      exact (integral_mono hint_n (integrable_const R) (fun ω ↦ (hw_u_bd (ω n).1).2)).trans
        (by simp)
    have hn_k : 0 ≤ ∫ ω, (w_k - BoundedMeasurable.const E m_k) (ω n).1
        ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
          (fun _ ↦ uK.continuous.measurable)) ∧
        ∫ ω, (w_k - BoundedMeasurable.const E m_k) (ω n).1
          ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
            (fun _ ↦ uK.continuous.measurable)) ≤ R := by
      have hm : Measurable (fun ω : ℕ → E × U ↦ (w_k - BoundedMeasurable.const E m_k) (ω n).1) :=
        (w_k - BoundedMeasurable.const E m_k).measurable_toFun.comp (measurable_pi_apply n).fst
      have hint_n : Integrable (fun ω : ℕ → E × U ↦ (w_k - BoundedMeasurable.const E m_k) (ω n).1)
          (trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
            (fun _ ↦ uK.continuous.measurable))) :=
        Integrable.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω ↦ by
          have h := hw_k_bd (ω n).1
          rw [hsub_k_fn, Real.norm_eq_abs, abs_of_nonneg h.1]
          exact h.2)
      refine ⟨integral_nonneg fun ω ↦ (hw_k_bd (ω n).1).1, ?_⟩
      exact (integral_mono hint_n (integrable_const R) (fun ω ↦ (hw_k_bd (ω n).1).2)).trans
        (by simp)
    have hdiff_n : (n : ℝ) * |lam_u - lam_k| ≤
        |∑ m ∈ Finset.range n,
          (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
            ∫ ω, c (ω m) ∂trajMeasure P x₁
              (AdmissibleStrategy.ofStationary uK uK.continuous.measurable))| + 2 * R := by
      rw [← abs_of_nonneg hnpos.le, ← abs_mul]
      have h_id : (n : ℝ) * (lam_u - lam_k) =
          (∑ m ∈ Finset.range n,
            (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
              ∫ ω, c (ω m) ∂trajMeasure P x₁
                (AdmissibleStrategy.ofStationary uK uK.continuous.measurable))) -
          ((w_u x₁ - m_u) - (w_k x₁ - m_k)) +
          ((∫ ω, (w_u - BoundedMeasurable.const E m_u) (ω n).1
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat))) -
            (∫ ω, (w_k - BoundedMeasurable.const E m_k) (ω n).1
              ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
                (fun _ ↦ uK.continuous.measurable)))) := by
        have hsub_pi_u : w_u.toFun - (BoundedMeasurable.const E m_u).toFun =
            fun z ↦ w_u z - m_u := by ext z; rfl
        have hsub_pi_k : w_k.toFun - (BoundedMeasurable.const E m_k).toFun =
            fun z ↦ w_k z - m_k := by ext z; rfl
        rw [Finset.sum_sub_distrib, ← hint_sum_u, ← hint_sum_k, htele_u, htele_k,
          hsub_pi_u, hsub_pi_k, hsub_u_fn, hsub_k_fn]
        dsimp only
        ring
      rw [h_id]
      have h_tri1 := abs_add_le
        ((∑ m ∈ Finset.range n,
          (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
            ∫ ω, c (ω m) ∂trajMeasure P x₁
              (AdmissibleStrategy.ofStationary uK uK.continuous.measurable))) -
        ((w_u x₁ - m_u) - (w_k x₁ - m_k)))
        ((∫ ω, (w_u - BoundedMeasurable.const E m_u) (ω n).1
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat))) -
          (∫ ω, (w_k - BoundedMeasurable.const E m_k) (ω n).1
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
              (fun _ ↦ uK.continuous.measurable))))
      have h_tri2 := abs_sub
        (∑ m ∈ Finset.range n,
          (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
            ∫ ω, c (ω m) ∂trajMeasure P x₁
              (AdmissibleStrategy.ofStationary uK uK.continuous.measurable)))
        ((w_u x₁ - m_u) - (w_k x₁ - m_k))
      have hb1 : |(w_u x₁ - m_u) - (w_k x₁ - m_k)| ≤ R := by
        rw [abs_le]; constructor <;> linarith [h0_u.1, h0_u.2, h0_k.1, h0_k.2]
      have hb2 : |(∫ ω, (w_u - BoundedMeasurable.const E m_u) (ω n).1
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_hat))) -
          (∫ ω, (w_k - BoundedMeasurable.const E m_k) (ω n).1
            ∂trajMeasure P x₁ (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ uK)
              (fun _ ↦ uK.continuous.measurable)))| ≤ R := by
        rw [abs_le]; constructor <;> linarith [hn_u.1, hn_u.2, hn_k.1, hn_k.2]
      linarith
    calc
      |lam_u - lam_k| = ((n : ℝ) * |lam_u - lam_k|) * (n : ℝ)⁻¹ := by field_simp
      _ ≤ (|∑ m ∈ Finset.range n,
            (∫ ω, c (ω m) ∂trajMeasure P x₁ (AdmissibleStrategy.ofStationary u_hat hu_hat) -
              ∫ ω, c (ω m) ∂trajMeasure P x₁
                (AdmissibleStrategy.ofStationary uK uK.continuous.measurable))| + 2 * R) *
          (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hdiff_n (inv_nonneg.mpr hnpos.le)
      _ ≤ ((n : ℝ) * (ε / 2) + 2 * R) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hnpos.le)
      _ = ε / 2 + (2 * R) * (n : ℝ)⁻¹ := by field_simp
      _ ≤ ε := by linarith
  have hlam_k_eq : avgReward P c x₀ (AdmissibleStrategy.ofStationary uK uK.continuous.measurable) =
      lam_k := (hval_k x₀).1
  have hle_sup := le_ciSup hbdd_cont uK
  rw [hlam_k_eq] at hle_sup
  linarith [(abs_le.mp htele_diff).2]

end ContinuousApproximation

end Papers.arxiv_2306_14224
