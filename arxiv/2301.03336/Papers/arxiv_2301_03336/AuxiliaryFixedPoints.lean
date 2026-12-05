module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03336.Defs

/-!
# Auxiliary Fixed-Point Theorems of Dhage Type

This module proves the three foundational fixed-point theorems in partially ordered metric and
Banach spaces stated in Section 2 of Fahem, Jeribi, and Kaddachi (`arXiv:2301.03336v1`):

- **Theorem 2.1**: Fixed-point existence and uniqueness for nondecreasing
  partially nonlinear $\mathcal{D}$-contractions on $T$-orbitally complete partially ordered
  metric spaces (`exists_fixedPoint_of_isPartiallyDContraction`,
  `existsUnique_fixedPoint_of_isPartiallyDContraction`).
- **Theorem 2.2**: Fixed-point existence for nondecreasing, continuous, partially
  compact operators when the order and norm are compatible
  (`exists_fixedPoint_of_isPartiallyCompact`).
- **Theorem 2.3**: Fixed-point existence and monotonic convergence of Picard
  iterates for nondecreasing, partially continuous, partially bounded, partially nonlinear
  $\mathcal{D}$-set-contractions (`exists_fixedPoint_of_isPartiallyDSetContraction`).

## Main declarations

- `Papers.arxiv_2301_03336.monotone_iterate_of_le`,
  `Papers.arxiv_2301_03336.antitone_iterate_of_ge`,
  `Papers.arxiv_2301_03336.isChain_orbit_of_comparable`: monotonicity and chain structure of
  Picard orbits starting from a sub- or super-fixed point.
- `Papers.arxiv_2301_03336.exists_fixedPoint_of_isPartiallyDContraction`,
  `Papers.arxiv_2301_03336.existsUnique_fixedPoint_of_isPartiallyDContraction`: Theorem 2.1.
- `Papers.arxiv_2301_03336.exists_fixedPoint_of_isPartiallyCompact`: Theorem 2.2.
- `Papers.arxiv_2301_03336.exists_fixedPoint_of_isPartiallyDSetContraction`: Theorem 2.3.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2301.03336v1`):

- Theorem 2.1 (`\label{lem1}`, `\cite{dhage}`): `exists_fixedPoint_of_isPartiallyDContraction`,
  `existsUnique_fixedPoint_of_isPartiallyDContraction`.
- Theorem 2.2 (`\label{dh}`, `\cite{dhage}`): `exists_fixedPoint_of_isPartiallyCompact`.
- Theorem 2.3 (`\label{dh1}`, `\cite{dhage1}`): `exists_fixedPoint_of_isPartiallyDSetContraction`.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology Dynamics

section OrbitHelpers

/-- Every iterate `(T^[n]) x₀` remains in `S` when `MapsTo T S S` and `x₀ ∈ S`. -/
theorem iterate_mem_of_mapsTo {E : Type*} {T : E → E} {S : Set E} (hmaps : MapsTo T S S)
    {x₀ : E} (hx₀ : x₀ ∈ S) (n : ℕ) : (T^[n]) x₀ ∈ S := by
  induction n with
  | zero => exact hx₀
  | succ n ih => rw [Function.iterate_succ_apply']; exact hmaps ih

variable {E : Type*} [Preorder E]

/-- If `T` is monotone on `S`, `MapsTo T S S`, and `x₀ ≤ T x₀`, then `n ↦ (T^[n]) x₀` is
monotone. -/
theorem monotone_iterate_of_le {T : E → E} {S : Set E} (hmaps : MapsTo T S S)
    (hmono : MonotoneOn T S) {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀) :
    Monotone (fun n ↦ (T^[n]) x₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hmono (iterate_mem_of_mapsTo hmaps hx₀ n)
      (iterate_mem_of_mapsTo hmaps hx₀ (n + 1)) ih

/-- If `T` is monotone on `S`, `MapsTo T S S`, and `T x₀ ≤ x₀`, then `n ↦ (T^[n]) x₀` is
antitone. -/
theorem antitone_iterate_of_ge {T : E → E} {S : Set E} (hmaps : MapsTo T S S)
    (hmono : MonotoneOn T S) {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : T x₀ ≤ x₀) :
    Antitone (fun n ↦ (T^[n]) x₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    have hm := hmono (iterate_mem_of_mapsTo hmaps hx₀ (n + 1))
      (iterate_mem_of_mapsTo hmaps hx₀ n) ih
    simpa only [Function.iterate_succ_apply'] using hm

/-- When `x₀ ≤ T x₀` or `T x₀ ≤ x₀`, the Picard orbit `{ (T^[n]) x₀ | n ∈ ℕ }` is a chain and
any two iterates are comparable. -/
theorem isChain_orbit_of_comparable {T : E → E} {S : Set E} (hmaps : MapsTo T S S)
    (hmono : MonotoneOn T S) {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    IsChain (· ≤ ·) (range fun n ↦ (T^[n]) x₀) ∧
      ∀ m n, AreComparable ((T^[m]) x₀) ((T^[n]) x₀) := by
  rcases h₀ with hle | hge
  · have hm := monotone_iterate_of_le hmaps hmono hx₀ hle
    refine ⟨?_, fun m n ↦ ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with hmn | hnm
      · exact Or.inl (hm hmn)
      · exact Or.inr (hm hnm)
    · rcases le_total m n with hmn | hnm
      · exact Or.inl (hm hmn)
      · exact Or.inr (hm hnm)
  · have ha := antitone_iterate_of_ge hmaps hmono hx₀ hge
    refine ⟨?_, fun m n ↦ ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with hmn | hnm
      · exact Or.inr (ha hmn)
      · exact Or.inl (ha hnm)
    · rcases le_total m n with hmn | hnm
      · exact Or.inr (ha hmn)
      · exact Or.inl (ha hnm)

end OrbitHelpers

section AuxiliaryTheorems

variable {E : Type*} [NormedAddCommGroup E] [PartialOrder E]

private lemma iterate_dfunction_nonneg {ψ : ℝ → ℝ} (hψ : IsDFunction ψ) {t : ℝ} (ht : 0 ≤ t)
    (m : ℕ) : 0 ≤ (ψ^[m]) t := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact hψ.nonneg ih

private lemma norm_iterate_succ_sub_le {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hψ : IsDFunction ψ) (hlip : ∀ x ∈ S, ∀ y ∈ S, AreComparable x y → ‖T x - T y‖ ≤ ψ ‖x - y‖)
    {u : ℕ → E} (huS : ∀ n, u n ∈ S) (huStep : ∀ n, u (n + 1) = T (u n))
    (hcomp : ∀ m n, AreComparable (u m) (u n)) (n : ℕ) :
    ‖u (n + 1) - u n‖ ≤ (ψ^[n]) ‖u 1 - u 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖u (n + 2) - u (n + 1)‖ ≤ ψ ‖u (n + 1) - u n‖ := by
      have h0 := hlip (u (n + 1)) (huS (n + 1)) (u n) (huS n) (hcomp (n + 1) n)
      rwa [← huStep (n + 1), ← huStep n] at h0
    rw [Function.iterate_succ_apply']
    exact hstep.trans
      (hψ.monotoneOn (norm_nonneg _) (iterate_dfunction_nonneg hψ (norm_nonneg _) n) ih)

private lemma cauchySeq_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hcon : IsPartiallyDContractionOn ψ T S) {u : ℕ → E} (huS : ∀ n, u n ∈ S)
    (huStep : ∀ n, u (n + 1) = T (u n)) (hcomp : ∀ m n, AreComparable (u m) (u n)) :
    CauchySeq u := by
  rcases hcon with ⟨⟨hψ, hlip⟩, hlt⟩
  have hstep_lim : Tendsto (fun n ↦ ‖u (n + 1) - u n‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hψ.tendsto_iterate_zero hlt (norm_nonneg _))
      (fun _ ↦ norm_nonneg _)
      (norm_iterate_succ_sub_le hψ hlip huS huStep hcomp)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hright : Tendsto ψ (nhdsWithin ε (Ici ε)) (nhds (ψ ε)) :=
    hψ.tendsto_nhdsWithin_Ici hε.le
  have hev_lt : ∀ᶠ t in nhdsWithin ε (Ici ε), ψ t < ε :=
    (tendsto_order.1 hright).2 ε (hlt ε hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_lt
  obtain ⟨η, hη, hη_ball⟩ := hev_lt
  have hη_half : ψ (ε + η / 2) < ε := by
    apply hη_ball
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith
    · exact mem_Ici.2 (by linarith)
  let δ := min (η / 2) ((ε - ψ (ε + η / 2)) / 2)
  have hδ : 0 < δ := lt_min (half_pos hη) (half_pos (sub_pos.2 hη_half))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hstep_lim δ hδ
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  by_contra! hge
  rw [dist_eq_norm] at hge
  have hex : ∃ k > m, ε ≤ ‖u k - u m‖ :=
    ⟨n, lt_of_le_of_ne hmn (by rintro rfl; simp at hge; linarith), norm_sub_rev (u m) (u n) ▸ hge⟩
  classical
  let k₀ := Nat.find hex
  have hk₀_gt : m < k₀ := (Nat.find_spec hex).1
  have hk₀_ge : ε ≤ ‖u k₀ - u m‖ := (Nat.find_spec hex).2
  have hk₀_prev : ‖u (k₀ - 1) - u m‖ < ε := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk₀_gt) with h1 | h1
    · have : k₀ - 1 = m := by omega
      rw [this, sub_self, norm_zero]; exact hε
    · by_contra! hprev
      have hk₀_sub_gt : m < k₀ - 1 := by omega
      exact Nat.find_min hex (by omega) ⟨hk₀_sub_gt, hprev⟩
  have hk₀_step : ‖u k₀ - u (k₀ - 1)‖ < δ := by
    have hk_eq : k₀ = (k₀ - 1) + 1 := by omega
    have hgeN : N ≤ k₀ - 1 := by omega
    have := hN (k₀ - 1) hgeN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    rwa [← hk_eq] at this
  have hsucc_step : ‖u (k₀ + 1) - u k₀‖ < δ := by
    have := hN k₀ (hm.trans hk₀_gt.le)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have hm_step : ‖u (m + 1) - u m‖ < δ := by
    have := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have hk₀_le : ‖u k₀ - u m‖ ≤ ε + η / 2 := by
    calc
      ‖u k₀ - u m‖ ≤ ‖u k₀ - u (k₀ - 1)‖ + ‖u (k₀ - 1) - u m‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ + ε := add_le_add hk₀_step.le hk₀_prev.le
      _ ≤ ε + η / 2 := by linarith [min_le_left (η / 2) ((ε - ψ (ε + η / 2)) / 2)]
  have hψ_le : ψ ‖u k₀ - u m‖ ≤ ψ (ε + η / 2) :=
    hψ.monotoneOn (norm_nonneg _) (mem_Ici.2 (by linarith)) hk₀_le
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub (u k₀) (u (m + 1)) (u m)
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub (u k₀) (u (k₀ + 1)) (u (m + 1))
  have hmid : ‖u (k₀ + 1) - u (m + 1)‖ ≤ ψ ‖u k₀ - u m‖ := by
    have h1 : u (k₀ + 1) = T (u k₀) := huStep k₀
    have h2 : u (m + 1) = T (u m) := huStep m
    rw [h1, h2]
    exact hlip (u k₀) (huS k₀) (u m) (huS m) (hcomp k₀ m)
  have hk₀_rev : ‖u k₀ - u (k₀ + 1)‖ < δ := by
    rw [norm_sub_rev]; exact hsucc_step
  have hδ2 : δ ≤ (ε - ψ (ε + η / 2)) / 2 := min_le_right _ _
  linarith

private lemma tendsto_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hcon : IsPartiallyDContractionOn ψ T S) {u : ℕ → E} {xStar : E}
    (huS : ∀ n, u n ∈ S) (hxStarS : xStar ∈ S)
    (hcomp : ∀ n, AreComparable (u n) xStar) (hlim : Tendsto u atTop (nhds xStar)) :
    Tendsto (fun n ↦ T (u n)) atTop (nhds (T xStar)) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  simp_rw [dist_eq_norm] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : ‖T (u n) - T xStar‖ ≤ ‖u n - xStar‖ := by
    rcases (norm_nonneg (u n - xStar)).eq_or_lt with h0 | hpos
    · have heq : u n = xStar := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
      simp [heq]
    · exact (hcon.1.2 (u n) (huS n) xStar hxStarS (hcomp n)).trans (hcon.2 _ hpos).le
  exact hsub.trans_lt (hN n hn)

/-- Theorem 2.1 of `arXiv:2301.03336v1` (Dhage 2013):
let `S` be a `T`-orbitally complete subset of a partially ordered normed space `E`, and let
`T : E → E` be nondecreasing on `S` and a partially nonlinear $\mathcal{D}$-contraction on `S`.
Assume either `T` is `T`-orbitally continuous on `S` or `E` is order regular. If there exists
`x₀ ∈ S` such that `x₀ ≤ T x₀` or `T x₀ ≤ x₀`, then `T` has a fixed point `x^* ∈ S`. -/
theorem exists_fixedPoint_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hcomp : IsOrbitallyCompleteOn T S) (hcon : IsPartiallyDContractionOn ψ T S)
    (hreg : IsOrbitallyContinuousOn T S ∨ IsOrderRegular E)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have huStep : ∀ n, u (n + 1) = T (u n) := fun n ↦ Function.iterate_succ_apply' T n x₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ h₀
  have hcauchy : CauchySeq u := cauchySeq_of_isPartiallyDContraction hcon huS huStep horb.2
  obtain ⟨xStar, hxStarS, hlim⟩ := hcomp x₀ hx₀ u (fun n ↦ ⟨n, rfl⟩) hcauchy
  refine ⟨xStar, hxStarS, ?_⟩
  have hlim_succ : Tendsto (fun n ↦ T (u n)) atTop (nhds xStar) := by
    have : (fun n ↦ T (u n)) = fun n ↦ u (n + 1) := funext fun n ↦ (huStep n).symm
    rw [this]
    exact hlim.comp (tendsto_add_atTop_nat 1)
  rcases hreg with horb_cont | horder_reg
  · exact tendsto_nhds_unique (horb_cont x₀ hx₀ u xStar (fun n ↦ ⟨n, rfl⟩) hlim) hlim_succ
  · have hcomp_xStar : ∀ n, AreComparable (u n) xStar := by
      rcases h₀ with hle | hge
      · exact fun n ↦
          Or.inl (horder_reg.1 u xStar (monotone_iterate_of_le hmaps hmono hx₀ hle) hlim n)
      · exact fun n ↦
          Or.inr (horder_reg.2 u xStar (antitone_iterate_of_ge hmaps hmono hx₀ hge) hlim n)
    have hT_lim := tendsto_of_isPartiallyDContraction hcon huS hxStarS hcomp_xStar hlim
    exact tendsto_nhds_unique hT_lim hlim_succ

/-- Directional refinement of Theorem 2.1 in an order-regular space `E`:
if `x₀ ≤ T x₀`, the resulting fixed point `x^* ∈ S` satisfies `x₀ ≤ x^*`. -/
theorem exists_fixedPoint_ge_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hcomp : IsOrbitallyCompleteOn T S) (hcon : IsPartiallyDContractionOn ψ T S)
    (hreg : IsOrderRegular E) {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀) :
    ∃ xStar ∈ S, T xStar = xStar ∧ x₀ ≤ xStar := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have huStep : ∀ n, u (n + 1) = T (u n) := fun n ↦ Function.iterate_succ_apply' T n x₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ (Or.inl h₀)
  have hcauchy : CauchySeq u := cauchySeq_of_isPartiallyDContraction hcon huS huStep horb.2
  obtain ⟨xStar, hxStarS, hlim⟩ := hcomp x₀ hx₀ u (fun n ↦ ⟨n, rfl⟩) hcauchy
  have hcomp_xStar : ∀ n, u n ≤ xStar :=
    hreg.1 u xStar (monotone_iterate_of_le hmaps hmono hx₀ h₀) hlim
  have hlim_succ : Tendsto (fun n ↦ T (u n)) atTop (nhds xStar) := by
    have : (fun n ↦ T (u n)) = fun n ↦ u (n + 1) := funext fun n ↦ (huStep n).symm
    rw [this]
    exact hlim.comp (tendsto_add_atTop_nat 1)
  have hT_lim := tendsto_of_isPartiallyDContraction hcon huS hxStarS
    (fun n ↦ Or.inl (hcomp_xStar n)) hlim
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hlim_succ, hcomp_xStar 0⟩

/-- Directional refinement of Theorem 2.1 in an order-regular space `E`:
if `T x₀ ≤ x₀`, the resulting fixed point `x^* ∈ S` satisfies `x^* ≤ x₀`. -/
theorem exists_fixedPoint_le_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hcomp : IsOrbitallyCompleteOn T S) (hcon : IsPartiallyDContractionOn ψ T S)
    (hreg : IsOrderRegular E) {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar ∧ xStar ≤ x₀ := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have huStep : ∀ n, u (n + 1) = T (u n) := fun n ↦ Function.iterate_succ_apply' T n x₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ (Or.inr h₀)
  have hcauchy : CauchySeq u := cauchySeq_of_isPartiallyDContraction hcon huS huStep horb.2
  obtain ⟨xStar, hxStarS, hlim⟩ := hcomp x₀ hx₀ u (fun n ↦ ⟨n, rfl⟩) hcauchy
  have hcomp_xStar : ∀ n, xStar ≤ u n :=
    hreg.2 u xStar (antitone_iterate_of_ge hmaps hmono hx₀ h₀) hlim
  have hlim_succ : Tendsto (fun n ↦ T (u n)) atTop (nhds xStar) := by
    have : (fun n ↦ T (u n)) = fun n ↦ u (n + 1) := funext fun n ↦ (huStep n).symm
    rw [this]
    exact hlim.comp (tendsto_add_atTop_nat 1)
  have hT_lim := tendsto_of_isPartiallyDContraction hcon huS hxStarS
    (fun n ↦ Or.inr (hcomp_xStar n)) hlim
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hlim_succ, hcomp_xStar 0⟩

/-- Uniqueness part of Theorem 2.1: under the hypotheses of
`exists_fixedPoint_of_isPartiallyDContraction`, if every pair of elements in `S` has a common upper
bound in `S` (or common lower bound in `S`), then the fixed point in `S` is unique. -/
theorem existsUnique_fixedPoint_of_isPartiallyDContraction {ψ : ℝ → ℝ} {T : E → E} {S : Set E}
    (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hcomp : IsOrbitallyCompleteOn T S) (hcon : IsPartiallyDContractionOn ψ T S)
    (hreg : IsOrbitallyContinuousOn T S ∨ IsOrderRegular E)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, (∃ u ∈ S, x ≤ u ∧ y ≤ u) ∨ (∃ l ∈ S, l ≤ x ∧ l ≤ y))
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃! xStar, xStar ∈ S ∧ T xStar = xStar := by
  obtain ⟨xStar, hxStarS, hxStarFix⟩ :=
    exists_fixedPoint_of_isPartiallyDContraction hmaps hmono hcomp hcon hreg hx₀ h₀
  refine ⟨xStar, ⟨hxStarS, hxStarFix⟩, ?_⟩
  rintro y ⟨hyS, hyFix⟩
  have hiter_fix : ∀ (z : E), T z = z → ∀ n, (T^[n]) z = z := by
    intro z hz n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hz]
  have hmono_iter_le : ∀ (a b : E), a ∈ S → b ∈ S → a ≤ b → ∀ m, (T^[m]) a ≤ (T^[m]) b := by
    intro a b haS hbS hab m
    induction m with
    | zero => exact hab
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (iterate_mem_of_mapsTo hmaps haS m) (iterate_mem_of_mapsTo hmaps hbS m) ih
  have hcomp_iter : ∀ (z w : E), z ∈ S → w ∈ S → T z = z → AreComparable z w → ∀ n,
      ‖z - (T^[n]) w‖ ≤ (ψ^[n]) ‖z - w‖ := by
    intro z w hzS hwS hzFix hzw n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp_n : AreComparable z ((T^[n]) w) := by
        rcases hzw with hle | hge
        · exact Or.inl (hiter_fix z hzFix n ▸ hmono_iter_le z w hzS hwS hle n)
        · exact Or.inr (hiter_fix z hzFix n ▸ hmono_iter_le w z hwS hzS hge n)
      have hstep : ‖z - T ((T^[n]) w)‖ ≤ ψ ‖z - (T^[n]) w‖ := by
        conv_lhs => rw [← hzFix]
        exact hcon.1.2 z hzS ((T^[n]) w) (iterate_mem_of_mapsTo hmaps hwS n) hcomp_n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep.trans (hcon.1.1.monotoneOn (norm_nonneg _)
        (iterate_dfunction_nonneg hcon.1.1 (norm_nonneg _) n) ih)
  obtain ⟨u, huS, hxu, hyu⟩ | ⟨l, hlS, hlx, hly⟩ := hbound y hyS xStar hxStarS
  · have hlim₁ := hcon.1.1.tendsto_iterate_zero hcon.2 (norm_nonneg (y - u))
    have hlim₂ := hcon.1.1.tendsto_iterate_zero hcon.2 (norm_nonneg (xStar - u))
    have hlim_sum : Tendsto (fun n ↦ (ψ^[n]) ‖y - u‖ + (ψ^[n]) ‖xStar - u‖) atTop (nhds 0) := by
      simpa only [add_zero] using hlim₁.add hlim₂
    have hnorm0 : ‖y - xStar‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine ge_of_tendsto' hlim_sum fun n ↦ ?_
      calc
        ‖y - xStar‖ ≤ ‖y - (T^[n]) u‖ + ‖(T^[n]) u - xStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖y - (T^[n]) u‖ + ‖xStar - (T^[n]) u‖ := by rw [norm_sub_rev ((T^[n]) u) xStar]
        _ ≤ (ψ^[n]) ‖y - u‖ + (ψ^[n]) ‖xStar - u‖ :=
          add_le_add (hcomp_iter y u hyS huS hyFix (Or.inl hxu) n)
            (hcomp_iter xStar u hxStarS huS hxStarFix (Or.inl hyu) n)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  · have hlim₁ := hcon.1.1.tendsto_iterate_zero hcon.2 (norm_nonneg (y - l))
    have hlim₂ := hcon.1.1.tendsto_iterate_zero hcon.2 (norm_nonneg (xStar - l))
    have hlim_sum : Tendsto (fun n ↦ (ψ^[n]) ‖y - l‖ + (ψ^[n]) ‖xStar - l‖) atTop (nhds 0) := by
      simpa only [add_zero] using hlim₁.add hlim₂
    have hnorm0 : ‖y - xStar‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine ge_of_tendsto' hlim_sum fun n ↦ ?_
      calc
        ‖y - xStar‖ ≤ ‖y - (T^[n]) l‖ + ‖(T^[n]) l - xStar‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖y - (T^[n]) l‖ + ‖xStar - (T^[n]) l‖ := by rw [norm_sub_rev ((T^[n]) l) xStar]
        _ ≤ (ψ^[n]) ‖y - l‖ + (ψ^[n]) ‖xStar - l‖ :=
          add_le_add (hcomp_iter y l hyS hlS hyFix (Or.inr hlx) n)
            (hcomp_iter xStar l hxStarS hlS hxStarFix (Or.inr hly) n)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- Theorem 2.2 of `arXiv:2301.03336v1` (Dhage 2013):
let `S` be a closed subset of a partially ordered Banach space `E`, and let `T : E → E` be
nondecreasing, continuous, and partially compact on `S`. If `≤` and `‖·‖` are compatible on `S`
and there exists `x₀ ∈ S` with `x₀ ≤ T x₀` or `T x₀ ≤ x₀`, then `T` has a fixed point `x^* ∈ S`. -/
theorem exists_fixedPoint_of_isPartiallyCompact {T : E → E} {S : Set E}
    (hclosed : IsClosed S) (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hcomp : IsPartiallyCompactOn T S) (hcont : ContinuousOn T S)
    (hcompat : IsOrderNormCompatibleOn S)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ h₀
  have hO_sub : range u ⊆ S := range_subset_iff.2 huS
  have hcl_comp : IsCompact (closure (T '' range u)) := hcomp (range u) hO_sub horb.1
  have hmem_cl : ∀ n, u (n + 1) ∈ closure (T '' range u) := fun n ↦
    subset_closure ⟨u n, ⟨n, rfl⟩, (Function.iterate_succ_apply' T n x₀).symm⟩
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hcl_comp.tendsto_subseq hmem_cl
  let ψ : ℕ → ℕ := fun k ↦ φ k + 1
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.succ_lt_succ (hφ_mono hab)
  have hxStarS : xStar ∈ S := hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ huS (ψ k))
  have hmon_or_anti : Monotone u ∨ Antitone u := by
    rcases h₀ with hle | hge
    · exact Or.inl (monotone_iterate_of_le hmaps hmono hx₀ hle)
    · exact Or.inr (antitone_iterate_of_ge hmaps hmono hx₀ hge)
  have hfull_lim : Tendsto u atTop (nhds xStar) :=
    hcompat u xStar huS hmon_or_anti ⟨ψ, hψ_mono, hφ_lim⟩
  have hT_lim : Tendsto (T ∘ u) atTop (nhds (T xStar)) :=
    (hcont xStar hxStarS).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hfull_lim, Eventually.of_forall huS⟩)
  have hT_lim' : Tendsto (T ∘ u) atTop (nhds xStar) := by
    have : T ∘ u = fun n ↦ u (n + 1) := funext fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
    rw [this]
    exact hfull_lim.comp (tendsto_add_atTop_nat 1)
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hT_lim'⟩

/-- Theorem 2.3 of `arXiv:2301.03336v1` (Dhage 2014):
let `S` be a closed subset of an order-regular partially ordered Banach space `E` such that `≤`
and `‖·‖` are compatible on `S`. Let `T : E → E` be nondecreasing, partially continuous,
partially bounded, and a partially nonlinear $\mathcal{D}$-set-contraction on `S`. If there exists
`x₀ ∈ S` with `x₀ ≤ T x₀` or `T x₀ ≤ x₀`, then `T` has a fixed point `x^* ∈ S` and `{T^[n] x₀}`
converges monotonically to `x^*`. -/
theorem exists_fixedPoint_of_isPartiallyDSetContraction [CompleteSpace E] {ψ : ℝ → ℝ}
    {T : E → E} {S : Set E}
    (hclosed : IsClosed S) (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatibleOn S)
    (hmaps : MapsTo T S S) (hmono : MonotoneOn T S)
    (hpcont : IsPartiallyContinuousOn T S) (hpbdd : IsPartiallyBoundedOn T S)
    (hsetcon : IsPartiallyDSetContractionOn ψ T S)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar ∧
      (Monotone (fun n ↦ (T^[n]) x₀) ∨ Antitone (fun n ↦ (T^[n]) x₀)) ∧
      Tendsto (fun n ↦ (T^[n]) x₀) atTop (nhds xStar) := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ h₀
  let O : Set E := range u
  have hO_sub : O ⊆ S := range_subset_iff.2 huS
  have hO_eq : O = ({x₀} : Set E) ∪ T '' O := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨u n, ⟨n, rfl⟩, (Function.iterate_succ_apply' T n x₀).symm⟩
    · rintro (rfl | ⟨_, ⟨n, rfl⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n + 1, Function.iterate_succ_apply' T n x₀⟩
  have hTO_bdd : IsBounded (T '' O) := hpbdd O hO_sub horb.1
  have hO_bdd : IsBounded O := by
    rw [hO_eq]; exact isBounded_singleton.union hTO_bdd
  have halpha_eq : kuratowskiMeasure O = kuratowskiMeasure (T '' O) := by
    calc
      kuratowskiMeasure O = kuratowskiMeasure (({x₀} : Set E) ∪ T '' O) := by rw [← hO_eq]
      _ = max (kuratowskiMeasure ({x₀} : Set E)) (kuratowskiMeasure (T '' O)) :=
        kuratowskiMeasure_union isBounded_singleton hTO_bdd
      _ = kuratowskiMeasure (T '' O) := by
        rw [kuratowskiMeasure_singleton, max_eq_right (kuratowskiMeasure_nonneg hTO_bdd)]
  have halpha_le : kuratowskiMeasure O ≤ ψ (kuratowskiMeasure O) := by
    conv_lhs => rw [halpha_eq]
    exact (hsetcon.1.2.2 O hO_sub horb.1 hO_bdd).2
  have halpha_zero : kuratowskiMeasure O = 0 := by
    by_contra! hne
    have hpos : 0 < kuratowskiMeasure O := lt_of_le_of_ne (kuratowskiMeasure_nonneg hO_bdd) hne.symm
    linarith [hsetcon.2 _ hpos]
  have hcl_comp : IsCompact (closure O) :=
    (kuratowskiMeasure_eq_zero_iff_isCompact_closure hO_bdd).1 halpha_zero
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcl_comp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hxStarS : xStar ∈ S := hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ huS (φ k))
  have hmon_or_anti : Monotone u ∨ Antitone u := by
    rcases h₀ with hle | hge
    · exact Or.inl (monotone_iterate_of_le hmaps hmono hx₀ hle)
    · exact Or.inr (antitone_iterate_of_ge hmaps hmono hx₀ hge)
  have hfull_lim : Tendsto u atTop (nhds xStar) :=
    hcompat u xStar huS hmon_or_anti ⟨φ, hφ_mono, hφ_lim⟩
  have hcomp_xStar : ∀ n, AreComparable (u n) xStar := by
    rcases h₀ with hle | hge
    · exact fun n ↦ Or.inl (hreg.1 u xStar (monotone_iterate_of_le hmaps hmono hx₀ hle) hfull_lim n)
    · exact fun n ↦ Or.inr (hreg.2 u xStar (antitone_iterate_of_ge hmaps hmono hx₀ hge) hfull_lim n)
  have hT_lim : Tendsto (T ∘ u) atTop (nhds (T xStar)) := by
    rw [Metric.tendsto_atTop] at hfull_lim ⊢
    simp_rw [dist_eq_norm] at hfull_lim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hpcont xStar hxStarS ε hε
    obtain ⟨N, hN⟩ := hfull_lim δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    exact hball (u n) (huS n) (hcomp_xStar n) (hN n hn)
  have hT_lim' : Tendsto (T ∘ u) atTop (nhds xStar) := by
    have : T ∘ u = fun n ↦ u (n + 1) := funext fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
    rw [this]
    exact hfull_lim.comp (tendsto_add_atTop_nat 1)
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hT_lim', hmon_or_anti, hfull_lim⟩

end AuxiliaryTheorems

end Papers.arxiv_2301_03336
