module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import Papers.arxiv_2303_13891.BlockCoupling
public import Papers.arxiv_2303_13891.AssociatedMarkovChain
public import Papers.arxiv_2303_13891.ErgodicDecomposition
public import Papers.arxiv_2303_13891.CoupledProcess
public import Papers.arxiv_2303_13891.CoupledMarginals
public import Papers.arxiv_2303_13891.CoupledMarginalsX

/-!
# Uniqueness of Doeblin Measures under Square-Root Variation Bound (Theorem 1)

Formalization of Section 2 and Theorem 1 of
`arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* Local cylinder observables (`cylinderIndicator`) and prefix cylinder separation via
  `exists_prefixProj_ne`.
* Uniform block-coupling diagonal lower bound at `ℓ = 0` from strict positivity `g > 0` on the
  compact space `ℕ → A` (`diag_blockCoupling_pos_of_regular`), combined with Lemma 1 (`lem_dtv`)
  for `ℓ ≥ 1` to instantiate the macro-block coupled process `coupledLaw` with
  `1 / K < p ℓ ≤ 1 / 2` (`ℓ ≥ 1`).
* **Theorem 1** (`thm_main`, `main.tex:403-409, 745-788`): every regular
  Doeblin function `g` on `ℕ → A` satisfying `limsup_{n → ∞} var_n(log g) √n < 2` admits a
  unique Doeblin measure.

## Main declarations

* `thm_main`: Theorem 1.

## Source correspondence

* `main.tex` (Theorem 1 `\label{thm:main}`, Subsection
  `\label{sec:pfmn}`, `main.tex:403-409, 745-788`):
  * Cylinder test function `f` measurable with respect to `\mathcal{F}_N`:
    `exists_prefixProj_ne`, `cylinderIndicator`.
  * Ergodic Birkhoff contradiction with `limsup_{n → ∞} Y^(n) / n = 1` and
    `\kappa(x^(n), x'^(n)) \ge Y^(n)`: `ergodic_coupled_contradiction`, `thm_main`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

section UniquenessProof

variable {A : Type*} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-! ### Local Cylinder Observables -/

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] in
private noncomputable def cylinderIndicator (n : ℕ) (p : Fin n → A) : C(ℕ → A, ℝ) where
  toFun := ({x : ℕ → A | TauCeti.Probability.prefixProj A n x = p}).indicator 1
  continuous_toFun := by
    let S : Set (ℕ → A) := {x : ℕ → A | TauCeti.Probability.prefixProj A n x = p}
    have hS_open : IsOpen S := (isOpen_discrete {p}).preimage (continuous_prefixProj n)
    have hS_closed : IsClosed S := (isClosed_discrete {p}).preimage (continuous_prefixProj n)
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S
    · exact ContinuousAt.congr continuousAt_const
        (Filter.eventuallyEq_of_mem (hS_open.mem_nhds hx) fun y hy ↦
          (indicator_of_mem hy (1 : (ℕ → A) → ℝ)).symm)
    · exact ContinuousAt.congr continuousAt_const
        (Filter.eventuallyEq_of_mem (hS_closed.isOpen_compl.mem_nhds hx) fun y hy ↦
          (indicator_of_notMem hy (1 : (ℕ → A) → ℝ)).symm)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] in
private lemma cylinderIndicator_eq_of_le_agreementLength {n N : ℕ} (hnN : n ≤ N)
    (p : Fin n → A) {x x' : ℕ → A} (hxx' : (N : ℕ∞) ≤ agreementLength x x') :
    cylinderIndicator n p x = cylinderIndicator n p x' := by
  have hpref : TauCeti.Probability.prefixProj A n x = TauCeti.Probability.prefixProj A n x' :=
    coe_le_agreementLength_iff.mp ((Nat.cast_le.mpr hnN).trans hxx')
  dsimp only [cylinderIndicator, ContinuousMap.coe_mk]
  by_cases hx : TauCeti.Probability.prefixProj A n x = p
  · have hx' : TauCeti.Probability.prefixProj A n x' = p := hpref.symm.trans hx
    simp [hx, hx']
  · have hx' : TauCeti.Probability.prefixProj A n x' ≠ p := fun h ↦ hx (hpref.trans h)
    simp [hx, hx']

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] in
private lemma cylinderIndicator_bounds (n : ℕ) (p : Fin n → A) (x : ℕ → A) :
    0 ≤ cylinderIndicator n p x ∧ cylinderIndicator n p x ≤ 1 := by
  dsimp only [cylinderIndicator, ContinuousMap.coe_mk]
  by_cases hx : TauCeti.Probability.prefixProj A n x = p <;> simp [hx]

/-! ### Initial-Block Diagonal Lower Bound and Trajectory Contradiction -/

private lemma exists_diag_maxBlockCoupling_pos {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g) (N : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ x x' : ℕ → A,
      q₀ ≤ (maxBlockCoupling g hg.1 N x x').real (Set.diagonal (Fin N → A)) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hg.exists_pos_le
  refine ⟨((δ₀ ^ N) ^ 2) / 2, by positivity, fun x x' ↦ ?_⟩
  let w₀ : Fin N → A := fun _ ↦ Classical.arbitrary A
  have hw_le : ∀ y : ℕ → A, δ₀ ^ N ≤ blockWeight g N y w₀ := by
    intro y
    rw [blockWeight_def]
    have hprod_le : ∀ s : Finset ℕ,
        ∏ _ ∈ s, δ₀ ≤ ∏ k ∈ s, g ((TauCeti.Probability.shift A)^[k] (prependWord w₀ y)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hδ₀_le _) ih (Finset.prod_nonneg fun _ _ ↦ hδ₀_pos.le) (hg.2 _).le
    calc δ₀ ^ N = ∏ _ ∈ Finset.range N, δ₀ := by simp
      _ ≤ ∏ k ∈ Finset.range N, g ((TauCeti.Probability.shift A)^[k] (prependWord w₀ y)) :=
          hprod_le _
  have hsqrt_le : δ₀ ^ N ≤ Real.sqrt (blockWeight g N x w₀ * blockWeight g N x' w₀) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (hw_le x) (hw_le x') (pow_nonneg hδ₀_pos.le N)
      (blockWeight_nonneg hg.1 N x w₀)
  have hH_ge : δ₀ ^ N ≤ ProbabilityTheory.hellingerAffinitySum Finset.univ
      (blockWeight g N x) (blockWeight g N x') :=
    hsqrt_le.trans (Finset.single_le_sum
      (f := fun w : Fin N → A ↦ Real.sqrt (blockWeight g N x w * blockWeight g N x' w))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ w₀))
  have hsq_ge : ((δ₀ ^ N) ^ 2) / 2 ≤
      (ProbabilityTheory.hellingerAffinitySum Finset.univ
        (blockWeight g N x) (blockWeight g N x')) ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hδ₀_pos.le N) hH_ge 2) (by positivity)
  exact hsq_ge.trans (hellingerAffinitySum_sq_div_two_le_maxBlockCoupling_diagonal g hg.1 N x x')

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] in
private lemma ergodic_coupled_contradiction {N K N₀ : ℕ} (hN₀ : N₀ ≤ N)
    {p₀ : Fin N₀ → A} {I₁ I₂ : ℝ} (hI : I₂ < I₁)
    {ω : ℕ → CoupState A}
    (hvalid : IsValidYPath N K (fun n ↦ (ω n).y))
    (hagree : ∀ n : ℕ, (((ω n).y).toNat : ℕ∞) ≤ agreementLength (ω n).x (ω n).x')
    (hbirk1 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, cylinderIndicator N₀ p₀ ((ω i).x)) atTop (nhds I₁))
    (hbirk2 : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, cylinderIndicator N₀ p₀ ((ω i).x')) atTop (nhds I₂))
    (hfreq : ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (1 - ε) * (n : ℝ) ≤ ((ω n).y : ℝ)) :
    False := by
  set f := cylinderIndicator N₀ p₀
  have hf_bounds : ∀ y : ℕ → A, 0 ≤ f y ∧ f y ≤ 1 := cylinderIndicator_bounds N₀ p₀
  have hdiff_le_one : ∀ i : ℕ, f ((ω i).x) - f ((ω i).x') ≤ 1 := fun i ↦ by
    linarith [(hf_bounds ((ω i).x)).2, (hf_bounds ((ω i).x')).1]
  have hy_step : ∀ {i n : ℕ}, i ≤ n → (ω n).y ≤ (ω i).y + ((n - i : ℕ) : ℤ) := by
    intro i n hin
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have h1 := hvalid.step_le_succ (i + d)
      have ih' := ih (Nat.le_add_right i d)
      push_cast at ih' ⊢
      linarith
  have hzero_of_ge : ∀ {i n : ℕ}, i < n →
      (n : ℤ) - ((ω n).y - (N : ℤ)) ≤ (i : ℤ) →
      f ((ω i).x) - f ((ω i).x') = 0 := by
    intro i n hin hi_ge
    have hy_ge : (N : ℤ) ≤ (ω i).y := by
      have h1 := hy_step hin.le
      have hcast : ((n - i : ℕ) : ℤ) = (n : ℤ) - (i : ℤ) := Int.ofNat_sub hin.le
      linarith
    have htoNat : N ≤ ((ω i).y).toNat := by omega
    have hagr_i : (N : ℕ∞) ≤ agreementLength (ω i).x (ω i).x' :=
      (Nat.cast_le.mpr htoNat).trans (hagree i)
    rw [cylinderIndicator_eq_of_le_agreementLength hN₀ p₀ hagr_i, sub_self]
  set Δ : ℝ := I₁ - I₂
  have hΔ_pos : 0 < Δ := sub_pos.mpr hI
  set ε : ℝ := Δ / 4
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hbirk_diff : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x'))) atTop (nhds Δ) := by
    have hsub := hbirk1.sub hbirk2
    refine hsub.congr fun n ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hev1 : ∀ᶠ n : ℕ in atTop,
      Δ / 2 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x')) :=
    (tendsto_order.mp hbirk_diff).1 (Δ / 2) (by linarith)
  have hev2 : ∀ᶠ n : ℕ in atTop, (1 + (N : ℝ)) * (n : ℝ)⁻¹ < Δ / 4 := by
    have ht : Tendsto (fun n : ℕ ↦ (1 + (N : ℝ)) * (n : ℝ)⁻¹) atTop (nhds 0) := by
      simpa using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (1 + (N : ℝ))
    exact (tendsto_order.mp ht).2 (Δ / 4) (by linarith)
  have hev_all : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      Δ / 2 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x')) ∧
      (1 + (N : ℝ)) * (n : ℝ)⁻¹ < Δ / 4 :=
    (Filter.eventually_ge_atTop 1).and (hev1.and hev2)
  obtain ⟨n, ⟨hn1, hbig, hsmall⟩, hy_large⟩ := (hev_all.and_frequently (hfreq ε hε_pos)).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let bad : ℕ → Prop := fun i ↦ (i : ℤ) < (n : ℤ) - ((ω n).y - (N : ℤ))
  classical
  have hsum_split : ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x')) ≤
      (Finset.filter bad (Finset.range n)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) bad]
    have hgood_zero : ∑ i ∈ Finset.filter (fun i ↦ ¬ bad i) (Finset.range n),
        (f ((ω i).x) - f ((ω i).x')) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact hzero_of_ge hi.1 (not_lt.mp hi.2)
    rw [hgood_zero, add_zero]
    calc ∑ i ∈ Finset.filter bad (Finset.range n), (f ((ω i).x) - f ((ω i).x'))
        ≤ ∑ _ ∈ Finset.filter bad (Finset.range n), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hdiff_le_one i
      _ = ((Finset.filter bad (Finset.range n)).card : ℝ) := by simp
  let M : ℕ := Nat.ceil (ε * (n : ℝ)) + N
  have hsub_M : Finset.filter bad (Finset.range n) ⊆ Finset.range M := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    have hbad_real : (i : ℝ) < (n : ℝ) - (((ω n).y : ℝ) - (N : ℝ)) := by exact_mod_cast hi.2
    have hceil : ε * (n : ℝ) ≤ (Nat.ceil (ε * (n : ℝ)) : ℝ) := Nat.le_ceil _
    have hi_lt_real : (i : ℝ) < (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith
    exact Nat.cast_lt.mp hi_lt_real
  have hcard_le : ((Finset.filter bad (Finset.range n)).card : ℝ) ≤
      ε * (n : ℝ) + (1 + (N : ℝ)) := by
    have hc1 : ((Finset.filter bad (Finset.range n)).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_M).trans_eq (Finset.card_range M)
    have hc2 : (Nat.ceil (ε * (n : ℝ)) : ℝ) < ε * (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hε_pos.le hn_pos.le)
    dsimp only [M] at hc1
    push_cast at hc1
    linarith
  have havg_le : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x')) ≤
      ε + (1 + (N : ℝ)) * (n : ℝ)⁻¹ := by
    calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f ((ω i).x) - f ((ω i).x'))
        ≤ (n : ℝ)⁻¹ * (ε * (n : ℝ) + (1 + (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (hsum_split.trans hcard_le) (by positivity)
      _ = ε * ((n : ℝ)⁻¹ * (n : ℝ)) + (1 + (N : ℝ)) * (n : ℝ)⁻¹ := by ring
      _ = ε + (1 + (N : ℝ)) * (n : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hn_pos.ne', mul_one]
  dsimp only [ε] at havg_le
  linarith

/-! ### Theorem 1 -/

/-- **Theorem 1** (`\label{thm:main}`, `main.tex:403-409, 745-788`): every regular Doeblin
function `g` on `ℕ → A` (`A` nonempty finite discrete) satisfying
`limsup_{n → ∞} var_n(log g) √n < 2` possesses a unique Doeblin measure. -/
theorem thm_main {g : (ℕ → A) → ℝ}
    (hg : IsRegularDoeblinFunction g)
    (hlim : Filter.limsup
      (fun n : ℕ ↦ ((variation n (Real.log ∘ g) * Real.sqrt n : ℝ) : EReal)) Filter.atTop < 2) :
    ∃! μ : Measure (ℕ → A), IsDoeblinMeasure g hg.isDoeblinFunction μ := by
  obtain ⟨μ₀, hμ₀⟩ := exists_isDoeblinMeasure hg.isDoeblinFunction
  refine ⟨μ₀, hμ₀, fun μ₁ hμ₁ ↦ ?_⟩
  by_contra hne
  obtain ⟨μ, μ', hμ, hμ', hErg, hErg', hμ_ne⟩ :=
    exists_ergodic_isDoeblinMeasure_ne_of_ne hg.isDoeblinFunction hμ₁ hμ₀ hne
  obtain ⟨N₀, p₀, hp₀⟩ : ∃ (N₀ : ℕ) (p₀ : Fin N₀ → A),
      μ {x | TauCeti.Probability.prefixProj A N₀ x = p₀} ≠
        μ' {x | TauCeti.Probability.prefixProj A N₀ x = p₀} := by
    have := hμ.1
    have := hμ'.1
    exact exists_prefixProj_ne (by rw [measure_univ, measure_univ]) hμ_ne
  let C₀ : Set (ℕ → A) := {x | TauCeti.Probability.prefixProj A N₀ x = p₀}
  have hC₀_meas : MeasurableSet C₀ :=
    ((isOpen_discrete {p₀}).preimage (continuous_prefixProj N₀)).measurableSet
  have hC₀_ne : μ.real C₀ ≠ μ'.real C₀ := by
    have := hμ.1
    have := hμ'.1
    intro heq
    apply hp₀
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ C₀) (measure_ne_top μ' C₀)).mp heq
  wlog hlt_real : μ'.real C₀ < μ.real C₀ generalizing μ μ' with hsymm
  · exact hsymm μ' μ hμ' hμ hErg' hErg hμ_ne.symm hp₀.symm hC₀_ne.symm
      (lt_of_le_of_ne (not_lt.mp hlt_real) hC₀_ne)
  have := hμ.1
  have := hμ'.1
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN₀N : N₀ ≤ N := le_max_right 1 N₀
  obtain ⟨q₀, hq₀_pos, hq₀_le⟩ := exists_diag_maxBlockCoupling_pos hg N
  obtain ⟨K, hK3, δ, hδ_gt, hδ_le⟩ := lem_dtv_exists_lower_bound hg hlim N
  have hK2 : 2 ≤ K := by omega
  let p : ℕ → ℝ := fun ℓ ↦ match ℓ with
    | 0 => min (1 / 2) q₀
    | _ + 1 => min (1 / 2) δ
  have hp0_pos : 0 < p 0 := lt_min (by norm_num) hq₀_pos
  have hp_pos : ∀ ℓ : ℕ, 0 < p ℓ := by
    intro ℓ
    cases ℓ with
    | zero => exact hp0_pos
    | succ m =>
      have hK_pos : (0 : ℝ) < K := by positivity
      exact lt_min (by norm_num) (lt_trans (one_div_pos.mpr hK_pos) hδ_gt)
  have hp_half : ∀ ℓ : ℕ, p ℓ ≤ 1 / 2 := fun ℓ ↦ by
    cases ℓ <;> exact min_le_left _ _
  have hp0 : ∀ ℓ : ℕ, 0 ≤ p ℓ := fun ℓ ↦ (hp_pos ℓ).le
  have hp1 : ∀ ℓ : ℕ, p ℓ ≤ 1 := fun ℓ ↦ (hp_half ℓ).trans (by norm_num)
  have hp_low : ∀ ℓ : ℕ, 1 ≤ ℓ → 1 / (K : ℝ) < p ℓ := by
    intro ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have hK_gt2 : (2 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 2 < K)
    have hK_lt : (1 / (K : ℝ)) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hK_gt2
    exact lt_min hK_lt hδ_gt
  have hpq_all : ∀ (ℓ : ℕ) (x x' : ℕ → A),
      ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg.isDoeblinFunction (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)) := by
    intro ℓ x x' hxx'
    cases ℓ with
    | zero =>
      rw [stepLen_zero]
      exact (min_le_right _ _).trans (hq₀_le x x')
    | succ m =>
      let B := N * K ^ m
      have hNB : N ≤ B := Nat.le_mul_of_pos_right N (by positivity)
      have hB_eq : (breakingState N K (m + 1)).toNat = B := by
        rw [breakingState_succ]
        have hcast : (N : ℤ) * (K : ℤ) ^ m = ((N * K ^ m : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, Int.toNat_natCast]
      have hstep_eq : stepLen N K (m + 1) = (K - 1) * B := by
        rw [stepLen_succ]
        dsimp only [B]
        ring
      have hagreeB : (B : ℕ∞) ≤ agreementLength x x' := hB_eq ▸ hxx'
      have hbound := hδ_le B hNB x x' hagreeB
      dsimp only [p]
      refine (min_le_right _ _).trans ?_
      revert hstep_eq
      generalize stepLen N K (m + 1) = b
      rintro rfl
      exact hbound
  set P := coupledLaw N K g hg.isDoeblinFunction p hp0 hp1 μ μ'
  have hae_agree : ∀ᵐ ω ∂P, ∀ n : ℕ,
      (((ω n).y).toNat : ℕ∞) ≤ agreementLength (ω n).x (ω n).x' :=
    ae_forall_agreementLength_ge hN1 hK2 hp_pos hp1 hpq_all μ μ'
  have hae_x : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, cylinderIndicator N₀ p₀ ((ω i).x))
      atTop (nhds (∫ y, cylinderIndicator N₀ p₀ y ∂μ)) := by
    have hmap := map_coupledLaw_x hN1 hK2 g hg.isDoeblinFunction p hp0 hp1 μ μ'
    have hbirk := ae_tendsto_birkhoffAverage_markovChainLaw hμ hErg
      (cylinderIndicator N₀ p₀).continuous
    rw [← hmap] at hbirk
    exact ae_of_ae_map (measurable_pi_iff.2 fun n ↦
      measurable_coupState_x.comp (measurable_pi_apply n)).aemeasurable hbirk
  have hae_x' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, cylinderIndicator N₀ p₀ ((ω i).x'))
      atTop (nhds (∫ y, cylinderIndicator N₀ p₀ y ∂μ')) := by
    have hmap := map_coupledLaw_x' hN1 hK2 g hg.isDoeblinFunction p hp0 hp1 μ μ'
    have hbirk := ae_tendsto_birkhoffAverage_markovChainLaw hμ' hErg'
      (cylinderIndicator N₀ p₀).continuous
    rw [← hmap] at hbirk
    exact ae_of_ae_map (measurable_pi_iff.2 fun n ↦
      measurable_coupState_x'.comp (measurable_pi_apply n)).aemeasurable hbirk
  have hae_y_valid : ∀ᵐ ω ∂P, IsValidYPath N K (fun n ↦ (ω n).y) := by
    have hmap := map_coupledLaw_y hN1 hK2 hp_pos hp1 hpq_all μ μ'
    have hval := (ae_validYPath hN1 hK2 p hp0 hp1).mono fun _ h ↦ h.2
    rw [← hmap] at hval
    exact ae_of_ae_map (measurable_pi_iff.2 fun n ↦
      measurable_coupState_y.comp (measurable_pi_apply n)).aemeasurable hval
  have hae_y_freq : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop, (1 - ε) * (n : ℝ) ≤ ((ω n).y : ℝ) := by
    have hmap := map_coupledLaw_y hN1 hK2 hp_pos hp1 hpq_all μ μ'
    have hfreq := prop_limsupY_frequently hN1 hK2 hp0 hp1 hp0_pos hp_low hp_half
    rw [← hmap] at hfreq
    exact ae_of_ae_map (measurable_pi_iff.2 fun n ↦
      measurable_coupState_y.comp (measurable_pi_apply n)).aemeasurable hfreq
  have hint_gt : ∫ y, cylinderIndicator N₀ p₀ y ∂μ' < ∫ y, cylinderIndicator N₀ p₀ y ∂μ := by
    have h1 : ∫ y, cylinderIndicator N₀ p₀ y ∂μ = μ.real C₀ := integral_indicator_one hC₀_meas
    have h2 : ∫ y, cylinderIndicator N₀ p₀ y ∂μ' = μ'.real C₀ := integral_indicator_one hC₀_meas
    rw [h1, h2]
    exact hlt_real
  obtain ⟨ω, hω_agree, hω_x, hω_x', hω_yv, hω_yf⟩ :=
    (hae_agree.and (hae_x.and (hae_x'.and (hae_y_valid.and hae_y_freq)))).exists
  exact ergodic_coupled_contradiction hN₀N hint_gt hω_yv hω_agree hω_x hω_x' hω_yf

end UniquenessProof

end Papers.arxiv_2303_13891
