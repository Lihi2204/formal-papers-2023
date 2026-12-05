module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RudinKeisler
public import Papers.arxiv_2305_19646.BorelQuasiOrders
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.Framework
public import Papers.arxiv_2305_19646.LebesgueBaire
public import Papers.arxiv_2305_19646.MeasurePreserving
public import Papers.arxiv_2305_19646.OracleHelpers
public import Papers.arxiv_2305_19646.PerfectSetCoding
public import Papers.arxiv_2305_19646.PointedTrees

/-!
# Ultrafilters on the Turing Degrees

Formalization of Section 5 (§5.1, §5.2, §5.3 Theorems 5.19–5.20, and §5.4 Proposition 5.21 &
Corollary 5.23, `main.tex:1343–1702`) of Patrick Lutz and Benjamin Siskind, *Part 1 of Martin's
Conjecture for order-preserving and measure-preserving functions* (`arXiv:2305.19646`, JAMS 2024),
under standard Lean axioms (with explicit `Descriptive.ProjectiveDeterminacy` and
`ProjectiveUniformization` hypotheses where the source uses $\mathrm{AD}$ or
$\mathrm{Unif}_{\mathbb{R}}$):

- **§5.1 Martin Measure & Pushforwards (`main.tex:1348–1434`)**: the Martin measure
  `martinFilterDeg` ($U_M$) is countably complete and a relative ultrafilter on `BorelDegSets`
  unconditionally under standard Lean axioms and on `ProjectiveDegSets` under
  `Descriptive.ProjectiveDeterminacy` (Theorem 5.2); restatements of `MartinLe` and `MartinEquiv`;
  pushforwards of measures (`Measure.map`), ultrafilters (`Ultrafilter.map`), and relative
  ultrafilters (`pushforwardFilter`); the image criterion (Lemma 5.6, `lemma:ultra_mpcondition`);
  and the equivalence between measure-preserving functions and functions preserving $U_M$
  (Proposition 5.7).
- **§5.2 Rudin–Keisler Order & Theorem 5.12 (`main.tex:1436–1492`)**: canonical
  `Ultrafilter.RudinKeislerLe` (principal ultrafilters are bottom, Example 5.9), relative
  Rudin–Keisler reducibility (`RelativeRKBelow`), projective degree functions (`ProjectiveDegFun`),
  and Theorem 5.12 (`thm:ultra_rk`): Part 1 of Martin's Conjecture is equivalent to minimality of
  $U_M$ among nonprincipal ultrafilters on $\mathcal{D}_T$ (both for real-induced projective maps
  under `ProjectiveDeterminacy` alone and for all `ProjectiveDegFun` maps under
  `ProjectiveDeterminacy` + `ProjectiveUniformization`).
- **§5.3 Non-Reducibility of $U_M$ to $U_L$ and $U_B$ (`main.tex:1618–1641`)**: Theorems 5.19
  (`thm:ultra_lebesgue`) and 5.20 (`thm:ultra_baire`): neither the Lebesgue filter $U_L$ nor the
  Baire filter $U_B$ lies Rudin–Keisler above $U_M$ via projective maps under
  `ProjectiveDeterminacy`.
- **§5.4 Characterization of $U_M$ & Almost Order-Preserving Functions (`main.tex:1648–1702`)**:
  Proposition 5.21 (`prop:mp_equalsmartin`, relative-ultrafilter form) and Corollary 5.23: Part 1
  of Martin's Conjecture holds for projective (and Borel) Turing-invariant almost
  order-preserving functions under `ProjectiveDeterminacy`.

## Main declarations
* `Papers.arxiv_2305_19646.martinFilterDeg`,
  `Papers.arxiv_2305_19646.isCountablyCompleteOn_martinFilterDeg`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_martinFilterDeg_borel`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_martinFilterDeg_projective`,
  `Papers.arxiv_2305_19646.martinLe_iff_mem_martinFilterDeg`,
  `Papers.arxiv_2305_19646.martinEquiv_iff_mem_martinFilterDeg`.
* `Papers.arxiv_2305_19646.pushforwardFilter`,
  `Papers.arxiv_2305_19646.pushforwardFilter_comp`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_pushforwardFilter`,
  `Papers.arxiv_2305_19646.ultrafilter_map_eq_iff_image_mem`,
  `Papers.arxiv_2305_19646.pushforwardFilter_eqOn_iff_image_mem`,
  `Papers.arxiv_2305_19646.isMeasurePreserving_iff_preserves_martinFilterDeg_borel`,
  `Papers.arxiv_2305_19646.isMeasurePreserving_iff_preserves_martinFilterDeg_projective`,
  `Papers.arxiv_2305_19646.isMeasurePreserving_iff_image_mem_martinFilterDeg_projective`.
* `Papers.arxiv_2305_19646.principal_rudinKeislerLe`,
  `Papers.arxiv_2305_19646.IsPrincipalRelativeUltrafilter`,
  `Papers.arxiv_2305_19646.RelativeRKBelow`,
  `Papers.arxiv_2305_19646.ProjectiveDegFun`,
  `Papers.arxiv_2305_19646.projectiveDegFun_inducedDegFun`,
  `Papers.arxiv_2305_19646.exists_projective_rep_of_projectiveDegFun`,
  `Papers.arxiv_2305_19646.MartinsConjecturePart1On`,
  `Papers.arxiv_2305_19646.isConstOnCone_iff_pushforward_isPrincipal_projective`,
  `Papers.arxiv_2305_19646.isAboveIdOnCone_iff_pushforward_eq_martin_projective`,
  `Papers.arxiv_2305_19646.martinsConjecturePart1_projective_iff_rk_minimal`,
  `Papers.arxiv_2305_19646.martinsConjecturePart1_projective_iff_rk_minimal_of_unif`.
* `Papers.arxiv_2305_19646.omega1CKDeg`,
  `Papers.arxiv_2305_19646.not_lebesgue_pushforward_cones_of_nullMeasurable`,
  `Papers.arxiv_2305_19646.not_rkBelow_martin_lebesgue_projective`,
  `Papers.arxiv_2305_19646.not_rkBelow_martin_lebesgue_projectiveSets`,
  `Papers.arxiv_2305_19646.not_baire_pushforward_cones_of_baireMeasurable`,
  `Papers.arxiv_2305_19646.not_rkBelow_martin_baire_projective`,
  `Papers.arxiv_2305_19646.not_rkBelow_martin_baire_projectiveSets`.
* `Papers.arxiv_2305_19646.eq_martinFilterDeg_of_cones_mem`,
  `Papers.arxiv_2305_19646.eq_martinFilterDeg_of_cones_mem_projective`,
  `Papers.arxiv_2305_19646.almostOrderPreserving_const_or_measurePreserving_projective`,
  `Papers.arxiv_2305_19646.part1_almostOrderPreserving_projective`,
  `Papers.arxiv_2305_19646.part1_almostOrderPreserving_borel`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 5.1 (L1348–1434): Martin measure, Theorem 5.2, pushforwards, Lemma 5.6
    (`lemma:ultra_mpcondition`), Proposition 5.7.
  - Section 5.2 (L1436–1492): Rudin–Keisler order, Example 5.9, Theorem 5.12 (`thm:ultra_rk`).
  - Section 5.3 (L1618–1641): Theorem 5.19 (`thm:ultra_lebesgue`), Theorem 5.20
    (`thm:ultra_baire`).
  - Section 5.4 (L1648–1702): Proposition 5.21 (`prop:mp_equalsmartin`), Corollary 5.23.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Cardinal Descriptive Filter MeasureTheory Ordinal Set TopologicalSpace Topology
open scoped ENNReal

/-! ### Private projective-set and product-space helpers -/

section Helpers

private theorem isProjectiveSet_of_measurableSet' {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : MeasurableSet A) : IsProjectiveSet A :=
  (measurableSet_iff_isProjectiveDelta_one.mp hA).isProjectiveSet le_rfl

private theorem isProjectiveSet_compl' {X : Type} [TopologicalSpace X] {A : Set X}
    (hA : IsProjectiveSet A) : IsProjectiveSet Aᶜ :=
  let ⟨n, hn, hAn⟩ := hA
  ⟨n + 1, Nat.le_add_left 1 n, hAn.isProjectivePi_compl.isProjectiveSigma_succ hn⟩

private theorem isProjectiveSet_inter' {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∩ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).inter (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_union' {X : Type} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {A B : Set X} (hA : IsProjectiveSet A) (hB : IsProjectiveSet B) : IsProjectiveSet (A ∪ B) :=
  let ⟨m, hm, hAm⟩ := hA
  let ⟨n, _, hBn⟩ := hB
  ⟨max m n, hm.trans (le_max_left m n),
    (hAm.mono (le_max_left m n)).union (hBn.mono (le_max_right m n))⟩

private theorem isProjectiveSet_exists_polish' {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∃ y : P, (x, y) ∈ B} :=
  let ⟨n, hn, hBn⟩ := hB; ⟨n, hn, hBn.setOf_exists_of_polish⟩

private theorem isProjectiveSet_forall_polish' {X P : Type} [TopologicalSpace X]
    [TopologicalSpace P] [PolishSpace P] {B : Set (X × P)} (hB : IsProjectiveSet B) :
    IsProjectiveSet {x : X | ∀ y : P, (x, y) ∈ B} := by
  have hEq : {x : X | ∀ y : P, (x, y) ∈ B} = ({x : X | ∃ y : P, (x, y) ∈ Bᶜ})ᶜ := by ext x; simp
  rw [hEq]
  exact isProjectiveSet_compl' (isProjectiveSet_exists_polish' (isProjectiveSet_compl' hB))

private theorem isProjectiveSet_turingLe_prod' :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} :=
  isProjectiveSet_of_measurableSet' measurableSet_turingLe_prod

private theorem isProjectiveSet_turingEquiv_prod :
    IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | turingEquiv p.1 p.2} := by
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | turingEquiv p.1 p.2} =
      {p | turingLe p.1 p.2} ∩ (Prod.swap ⁻¹' {p | turingLe p.1 p.2}) := by
    ext ⟨x, y⟩; simp [turingEquiv_iff]
  rw [hEq]
  exact isProjectiveSet_inter' isProjectiveSet_turingLe_prod'
    (isProjectiveSet_turingLe_prod'.preimage continuous_swap)

private theorem isBorelDegSet_degCone (d : TotalTuringDegree) : degCone d ∈ BorelDegSets := by
  obtain ⟨a, rfl⟩ := degT_surjective d
  exact measurableSet_turingCone a

private theorem isBorelDegSet_singleton (d : TotalTuringDegree) :
    ({d} : Set TotalTuringDegree) ∈ BorelDegSets := by
  obtain ⟨a, rfl⟩ := degT_surjective d
  exact measurableSet_turingEquiv_class a

private theorem borelDegSets_subset_projectiveDegSets : BorelDegSets ⊆ ProjectiveDegSets :=
  fun _ hA ↦ isProjectiveSet_of_measurableSet' hA

private theorem isProjectiveDegSet_degCone (d : TotalTuringDegree) :
    degCone d ∈ ProjectiveDegSets :=
  borelDegSets_subset_projectiveDegSets (isBorelDegSet_degCone d)

private theorem isProjectiveDegSet_singleton (d : TotalTuringDegree) :
    ({d} : Set TotalTuringDegree) ∈ ProjectiveDegSets :=
  borelDegSets_subset_projectiveDegSets (isBorelDegSet_singleton d)

private theorem isProjectiveDegSet_compl {A : Set TotalTuringDegree}
    (hA : A ∈ ProjectiveDegSets) : Aᶜ ∈ ProjectiveDegSets := by
  change IsProjectiveSet (degT ⁻¹' Aᶜ)
  rw [preimage_compl]
  exact isProjectiveSet_compl' hA

private theorem bodd_two_mul (k : ℕ) : (2 * k).bodd = false := by
  simp [Nat.bodd_mul]

private theorem bodd_two_mul_add_one (k : ℕ) : (2 * k + 1).bodd = true := by
  simp [Nat.bodd_mul]

private theorem div2_two_mul (k : ℕ) : (2 * k).div2 = k := by
  rw [Nat.div2_val]; omega

private theorem div2_two_mul_add_one (k : ℕ) : (2 * k + 1).div2 = k := by
  rw [Nat.div2_val]; omega

private theorem two_mul_div2_of_bodd_false {n : ℕ} (hn : n.bodd = false) : 2 * n.div2 = n := by
  have h := Nat.bodd_add_div2 n
  rw [hn] at h
  simpa using h

private theorem two_mul_div2_add_one_of_bodd_true {n : ℕ} (hn : n.bodd = true) :
    2 * n.div2 + 1 = n := by
  have h := Nat.bodd_add_div2 n
  rw [hn] at h
  simp only [Bool.toNat_true] at h
  omega

/-- Canonical homeomorphism `(ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool)` interleaving coordinates via
`turingJoin`. -/
private def pairCantor : (ℕ → Bool) × (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun p := turingJoin p.1 p.2
  invFun z := (fun k ↦ z (2 * k), fun k ↦ z (2 * k + 1))
  left_inv := fun ⟨x, y⟩ ↦ by
    ext k
    · change turingJoin x y (2 * k) = x k
      rw [turingJoin_def]; dsimp only; rw [bodd_two_mul, div2_two_mul]; rfl
    · change turingJoin x y (2 * k + 1) = y k
      rw [turingJoin_def]; dsimp only; rw [bodd_two_mul_add_one, div2_two_mul_add_one]; rfl
  right_inv z := by
    funext n
    simp only [turingJoin_def]
    cases hn : n.bodd
    · simp [two_mul_div2_of_bodd_false hn]
    · simp [two_mul_div2_add_one_of_bodd_true hn]
  continuous_toFun := continuous_turingJoin
  continuous_invFun :=
    (continuous_pi fun k ↦ continuous_apply (2 * k)).prodMk
      (continuous_pi fun k ↦ continuous_apply (2 * k + 1))

private theorem measurePreserving_pairCantor :
    MeasureTheory.MeasurePreserving pairCantor
      (cantorMeasure.prod cantorMeasure) cantorMeasure := by
  refine ⟨pairCantor.continuous.measurable, ?_⟩
  rw [cantorMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ fairCoinMeasure) fun s t ht ↦ ?_
  let sEven : Finset ℕ := s.filter fun n ↦ !n.bodd
  let sOdd : Finset ℕ := s.filter fun n ↦ n.bodd
  let s₀ : Finset ℕ := sEven.image Nat.div2
  let s₁ : Finset ℕ := sOdd.image Nat.div2
  let t₀ : ℕ → Set Bool := fun k ↦ t (2 * k)
  let t₁ : ℕ → Set Bool := fun k ↦ t (2 * k + 1)
  have hpair : ∀ x y n, pairCantor (x, y) n = if n.bodd = true then y n.div2 else x n.div2 :=
    fun x y n ↦ by change turingJoin x y n = _; rw [turingJoin_def]
  have hpre : pairCantor ⁻¹' ((s : Set ℕ).pi t) =
      ((s₀ : Set ℕ).pi t₀) ×ˢ ((s₁ : Set ℕ).pi t₁) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro h
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hns, hnb⟩ := Finset.mem_filter.mp hn
        have hbf : n.bodd = false := Bool.eq_false_iff.mpr (by simpa using hnb)
        have hxn := h n hns
        rw [hpair, hbf] at hxn
        change x n.div2 ∈ t (2 * n.div2)
        rw [two_mul_div2_of_bodd_false hbf]
        simpa using hxn
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hns, hnb⟩ := Finset.mem_filter.mp hn
        have hyn := h n hns
        rw [hpair, hnb] at hyn
        change y n.div2 ∈ t (2 * n.div2 + 1)
        rw [two_mul_div2_add_one_of_bodd_true hnb]
        simpa using hyn
    · rintro ⟨hx, hy⟩ n hns
      rw [hpair]
      cases hnb : n.bodd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hn_mem : n.div2 ∈ s₀ :=
          Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hns, by simp [hnb]⟩, rfl⟩
        have hmem : x n.div2 ∈ t (2 * n.div2) := hx n.div2 hn_mem
        rwa [two_mul_div2_of_bodd_false hnb] at hmem
      · simp only [↓reduceIte]
        have hn_mem : n.div2 ∈ s₁ :=
          Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hns, hnb⟩, rfl⟩
        have hmem : y n.div2 ∈ t (2 * n.div2 + 1) := hy n.div2 hn_mem
        rwa [two_mul_div2_add_one_of_bodd_true hnb] at hmem
  have hmeas_pi : MeasurableSet ((s : Set ℕ).pi t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply pairCantor.continuous.measurable hmeas_pi, hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun k _ ↦ ht (2 * k)),
    Measure.infinitePi_pi _ (fun k _ ↦ ht (2 * k + 1))]
  have hinj_even : Set.InjOn Nat.div2 (sEven : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' : a.bodd = false := by
      have := (Finset.mem_filter.mp ha).2; simpa using this
    have hb' : b.bodd = false := by
      have := (Finset.mem_filter.mp hb).2; simpa using this
    rw [← two_mul_div2_of_bodd_false ha', ← two_mul_div2_of_bodd_false hb', hab]
  have hinj_odd : Set.InjOn Nat.div2 (sOdd : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' : a.bodd = true := (Finset.mem_filter.mp ha).2
    have hb' : b.bodd = true := (Finset.mem_filter.mp hb).2
    rw [← two_mul_div2_add_one_of_bodd_true ha', ← two_mul_div2_add_one_of_bodd_true hb', hab]
  have hprod_even : ∏ k ∈ s₀, fairCoinMeasure (t (2 * k)) =
      ∏ n ∈ sEven, fairCoinMeasure (t n) := by
    rw [Finset.prod_image hinj_even]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    have hnb : n.bodd = false := by have := (Finset.mem_filter.mp hn).2; simpa using this
    rw [two_mul_div2_of_bodd_false hnb]
  have hprod_odd : ∏ k ∈ s₁, fairCoinMeasure (t (2 * k + 1)) =
      ∏ n ∈ sOdd, fairCoinMeasure (t n) := by
    rw [Finset.prod_image hinj_odd]
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    rw [two_mul_div2_add_one_of_bodd_true (Finset.mem_filter.mp hn).2]
  rw [hprod_even, hprod_odd, mul_comm]
  have hfilter : sEven = s.filter (fun n ↦ ¬ (n.bodd = true)) := by
    ext n; simp [sEven]
  rw [hfilter]
  exact Finset.prod_filter_mul_prod_filter_not s (fun n ↦ n.bodd = true)
    (fun n ↦ fairCoinMeasure (t n))

/-- Under `ProjectiveDeterminacy`, every projective subset of `2^ω × 2^ω` is null-measurable for
the product Lebesgue measure `cantorMeasure.prod cantorMeasure`. -/
theorem nullMeasurableSet_prod_of_projectiveDeterminacy (hPD : ProjectiveDeterminacy)
    {A : Set ((ℕ → Bool) × (ℕ → Bool))} (hA : IsProjectiveSet A) :
    NullMeasurableSet A (cantorMeasure.prod cantorMeasure) := by
  have hB : NullMeasurableSet (pairCantor.symm ⁻¹' A) cantorMeasure :=
    nullMeasurableSet_of_projectiveDeterminacy hPD (hA.preimage pairCantor.symm.continuous)
  have hEq : pairCantor ⁻¹' (pairCantor.symm ⁻¹' A) = A := by
    ext p; simp
  rw [← hEq]
  exact hB.preimage measurePreserving_pairCantor.quasiMeasurePreserving

/-- Under `ProjectiveDeterminacy`, every projective subset of `2^ω × 2^ω` has the property of
Baire. -/
theorem baireMeasurableSet_prod_of_projectiveDeterminacy (hPD : ProjectiveDeterminacy)
    {A : Set ((ℕ → Bool) × (ℕ → Bool))} (hA : IsProjectiveSet A) :
    BaireMeasurableSet A := by
  have hB : BaireMeasurableSet (pairCantor.symm ⁻¹' A) :=
    baireMeasurableSet_of_projectiveDeterminacy hPD (hA.preimage pairCantor.symm.continuous)
  have hEq : pairCantor ⁻¹' (pairCantor.symm ⁻¹' A) = A := by
    ext p; simp
  rw [← hEq]
  exact hB.preimage pairCantor.continuous pairCantor.isOpenMap

end Helpers

/-! ### 1. Section 5.1: Martin Measure & Pushforwards (`main.tex:1348–1434`) -/

/-- The **Martin measure** (cone filter) $U_M$ on total Turing degrees (`main.tex:1350–1355`):
the family of sets of total Turing degrees containing a Turing cone. -/
def martinFilterDeg : Set (Set TotalTuringDegree) :=
  {A : Set TotalTuringDegree | ∃ d : TotalTuringDegree, degCone d ⊆ A}

/-- Definitional unfolding of `martinFilterDeg`. -/
theorem martinFilterDeg_def :
    martinFilterDeg = {A : Set TotalTuringDegree | ∃ d : TotalTuringDegree, degCone d ⊆ A} := rfl

/-- Membership characterization for `martinFilterDeg`. -/
@[simp] theorem mem_martinFilterDeg_iff {A : Set TotalTuringDegree} :
    A ∈ martinFilterDeg ↔ ∃ d : TotalTuringDegree, degCone d ⊆ A := Iff.rfl

/-- Every Turing cone belongs to `martinFilterDeg`. -/
theorem degCone_mem_martinFilterDeg (d : TotalTuringDegree) : degCone d ∈ martinFilterDeg :=
  ⟨d, Subset.rfl⟩

/-- **Theorem 5.2 (countable completeness)** (`main.tex:1348, 1359–1361`): unconditionally under
standard Lean axioms, `martinFilterDeg` is countably complete on any collection `ℬ` of sets of
total Turing degrees, witnessed by `uniformJoin`. -/
theorem isCountablyCompleteOn_martinFilterDeg (ℬ : Set (Set TotalTuringDegree)) :
    IsCountablyCompleteOn ℬ martinFilterDeg := by
  intro A hA
  have hreal : ∀ n : ℕ, ∃ x : ℕ → Bool, degCone (degT x) ⊆ A n := fun n ↦ by
    obtain ⟨d, hd⟩ := (hA n).2
    obtain ⟨x, rfl⟩ := degT_surjective d
    exact ⟨x, hd⟩
  choose x hx using hreal
  refine ⟨degT (uniformJoin x), fun e he ↦ mem_iInter.mpr fun n ↦ hx n ?_⟩
  exact le_trans (turingLe_uniformJoin x n) he

private theorem isRelativeUltrafilter_martinFilterDeg_of_cone {ℬ : Set (Set TotalTuringDegree)}
    (hcone : ∀ A ∈ ℬ, (∃ d, degCone d ⊆ A) ∨ (∃ d, degCone d ⊆ Aᶜ)) :
    IsRelativeUltrafilter ℬ martinFilterDeg := by
  refine ⟨⟨botDeg, subset_univ _⟩, ?_, ?_, ?_, hcone⟩
  · rintro ⟨d, hd⟩
    exact hd (le_refl d)
  · rintro A B _ _ ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
    exact ⟨supDeg d₁ d₂, fun e he ↦
      ⟨hd₁ (le_trans (le_supDeg_left d₁ d₂) he), hd₂ (le_trans (le_supDeg_right d₁ d₂) he)⟩⟩
  · rintro A B _ _ ⟨d, hd⟩ hAB
    exact ⟨d, hd.trans hAB⟩

/-- **Theorem 5.2 (Martin, Borel)** (`main.tex:1359–1361`): unconditionally under standard Lean
axioms, the Martin measure `martinFilterDeg` is a relative ultrafilter on `BorelDegSets`. -/
theorem isRelativeUltrafilter_martinFilterDeg_borel :
    IsRelativeUltrafilter BorelDegSets martinFilterDeg :=
  isRelativeUltrafilter_martinFilterDeg_of_cone fun _ hA ↦ martin_cone_theorem_deg_borel hA

/-- **Theorem 5.2 (Martin, Projective)** (`main.tex:1359–1361`): under
`Descriptive.ProjectiveDeterminacy`, `martinFilterDeg` is a relative ultrafilter on
`ProjectiveDegSets`. -/
theorem isRelativeUltrafilter_martinFilterDeg_projective (hPD : ProjectiveDeterminacy) :
    IsRelativeUltrafilter ProjectiveDegSets martinFilterDeg :=
  isRelativeUltrafilter_martinFilterDeg_of_cone fun _ hA ↦
    martin_cone_theorem_deg_projective hPD hA

/-- Restatement of the Martin order $f \le_M g$ via `martinFilterDeg` (`main.tex:1365`): for
Turing-invariant `f, g`, $f \le_M g$ iff $F(\mathbf{x}) \le_T G(\mathbf{x})$ for $U_M$-almost
every $\mathbf{x}$. -/
theorem martinLe_iff_mem_martinFilterDeg {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsTuringInvariant f) (hg : IsTuringInvariant g) :
    MartinLe f g ↔
      {d : TotalTuringDegree | inducedDegFun f d ≤ inducedDegFun g d} ∈ martinFilterDeg := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨degT a, fun e he ↦ ?_⟩
    obtain ⟨x, rfl⟩ := degT_surjective e
    rw [mem_ofPred_eq, inducedDegFun_degT hf, inducedDegFun_degT hg]
    exact ha x he
  · rintro ⟨d, hd⟩
    obtain ⟨a, rfl⟩ := degT_surjective d
    refine ⟨a, fun x hx ↦ ?_⟩
    have hmem := hd hx
    rw [mem_ofPred_eq, inducedDegFun_degT hf, inducedDegFun_degT hg] at hmem
    exact hmem

/-- Restatement of Martin equivalence $f \equiv_M g$ via `martinFilterDeg` (`main.tex:1366`): for
Turing-invariant `f, g`, $f \equiv_M g$ iff $F(\mathbf{x}) = G(\mathbf{x})$ for $U_M$-almost every
$\mathbf{x}$. -/
theorem martinEquiv_iff_mem_martinFilterDeg {f g : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsTuringInvariant f) (hg : IsTuringInvariant g) :
    MartinEquiv f g ↔
      {d : TotalTuringDegree | inducedDegFun f d = inducedDegFun g d} ∈ martinFilterDeg := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨degT a, fun e he ↦ ?_⟩
    obtain ⟨x, rfl⟩ := degT_surjective e
    rw [mem_ofPred_eq, inducedDegFun_degT hf, inducedDegFun_degT hg]
    exact ha x he
  · rintro ⟨d, hd⟩
    obtain ⟨a, rfl⟩ := degT_surjective d
    refine ⟨a, fun x hx ↦ ?_⟩
    have hmem := hd hx
    rw [mem_ofPred_eq, inducedDegFun_degT hf, inducedDegFun_degT hg] at hmem
    exact hmem

/-- Functoriality of canonical Mathlib pushforward measures (`main.tex:1380–1391`):
$(g \circ f)_* \mu = g_* (f_* \mu)$. -/
theorem measure_map_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : β → γ} (hg : Measurable g) (hf : Measurable f)
    (μ : Measure α) :
    Measure.map (g ∘ f) μ = Measure.map g (Measure.map f μ) :=
  (Measure.map_map hg hf).symm

/-- Functoriality of canonical Mathlib ultrafilter pushforwards (`main.tex:1399–1401`):
$(g \circ f)_* U = g_* (f_* U)$. -/
theorem ultrafilter_map_comp {α β γ : Type*} (f : α → β) (g : β → γ) (U : Ultrafilter α) :
    Ultrafilter.map (g ∘ f) U = Ultrafilter.map g (Ultrafilter.map f U) :=
  (U.map_map f g).symm

/-- The **pushforward** $F_* U$ of a family `U : Set (Set α)` along `F : α → β`
(`main.tex:1380–1401`): `B ∈ pushforwardFilter F U ↔ F ⁻¹' B ∈ U`. -/
def pushforwardFilter {α β : Type*} (F : α → β) (U : Set (Set α)) : Set (Set β) :=
  {B : Set β | F ⁻¹' B ∈ U}

/-- Definitional unfolding of `pushforwardFilter`. -/
theorem pushforwardFilter_def {α β : Type*} (F : α → β) (U : Set (Set α)) :
    pushforwardFilter F U = {B : Set β | F ⁻¹' B ∈ U} := rfl

/-- Membership characterization for `pushforwardFilter`. -/
@[simp] theorem mem_pushforwardFilter_iff {α β : Type*} {F : α → β} {U : Set (Set α)}
    {B : Set β} : B ∈ pushforwardFilter F U ↔ F ⁻¹' B ∈ U := Iff.rfl

/-- Functoriality of `pushforwardFilter` (`main.tex:1391`): $(G \circ F)_* U = G_* (F_* U)$. -/
theorem pushforwardFilter_comp {α β γ : Type*} (F : α → β) (G : β → γ) (U : Set (Set α)) :
    pushforwardFilter (G ∘ F) U = pushforwardFilter G (pushforwardFilter F U) := rfl

/-- **Proposition 5.5** (`main.tex:1399–1401`, relative ultrafilter form): if `U` is a relative
ultrafilter on `𝒜` and `F ⁻¹' B ∈ 𝒜` for every `B ∈ ℬ`, then `pushforwardFilter F U` is a relative
ultrafilter on `ℬ`. -/
theorem isRelativeUltrafilter_pushforwardFilter {𝒜 ℬ U : Set (Set TotalTuringDegree)}
    {F : TotalTuringDegree → TotalTuringDegree} (hU : IsRelativeUltrafilter 𝒜 U)
    (hpre : ∀ B ∈ ℬ, F ⁻¹' B ∈ 𝒜) :
    IsRelativeUltrafilter ℬ (pushforwardFilter F U) := by
  refine ⟨by simpa [pushforwardFilter] using hU.1, by simpa [pushforwardFilter] using hU.2.1,
    ?_, ?_, ?_⟩
  · intro A B hA hB hAU hBU
    exact hU.2.2.1 (hpre A hA) (hpre B hB) hAU hBU
  · intro A B hA hB hAU hAB
    exact hU.2.2.2.1 (hpre A hA) (hpre B hB) hAU (preimage_mono hAB)
  · intro A hA
    simpa [pushforwardFilter, preimage_compl] using hU.2.2.2.2 (F ⁻¹' A) (hpre A hA)

/-- Pushforwards preserve countable completeness on relative classes. -/
theorem isCountablyCompleteOn_pushforwardFilter {𝒜 ℬ U : Set (Set TotalTuringDegree)}
    {F : TotalTuringDegree → TotalTuringDegree} (hU : IsCountablyCompleteOn 𝒜 U)
    (hpre : ∀ B ∈ ℬ, F ⁻¹' B ∈ 𝒜) :
    IsCountablyCompleteOn ℬ (pushforwardFilter F U) := fun A hA ↦ by
  change F ⁻¹' (⋂ n, A n) ∈ U
  rw [preimage_iInter]
  exact hU (fun n ↦ F ⁻¹' A n) fun n ↦ ⟨hpre (A n) (hA n).1, (hA n).2⟩

/-- **Lemma 5.6** (`lemma:ultra_mpcondition`, `main.tex:1405–1419`, canonical `Ultrafilter` form):
for ultrafilters `U` on `α` and `V` on `β`, `Ultrafilter.map f U = V` if and only if `f '' A ∈ V`
for every `A ∈ U`. -/
theorem ultrafilter_map_eq_iff_image_mem {α β : Type*} (U : Ultrafilter α) (V : Ultrafilter β)
    (f : α → β) :
    Ultrafilter.map f U = V ↔ ∀ A ∈ U, f '' A ∈ V := by
  constructor
  · intro hmap A hA
    rw [← hmap, Ultrafilter.mem_map]
    exact Filter.mem_of_superset hA (subset_preimage_image f A)
  · intro himg
    have hfwd : ∀ B : Set β, f ⁻¹' B ∈ U → B ∈ V := fun B hB ↦
      Filter.mem_of_superset (himg (f ⁻¹' B) hB) (image_preimage_subset f B)
    ext B
    rw [Ultrafilter.mem_map]
    refine ⟨hfwd B, fun hBV ↦ ?_⟩
    by_contra hnot
    have hcomplU : f ⁻¹' Bᶜ ∈ U := by
      rw [preimage_compl]
      exact (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
    have hcomplV : Bᶜ ∈ V := hfwd Bᶜ hcomplU
    exact Filter.empty_notMem (V : Filter β)
      (inter_compl_self B ▸ Filter.inter_mem hBV hcomplV)

/-- **Lemma 5.6** (`lemma:ultra_mpcondition`, `main.tex:1405–1419`, relative ultrafilter form):
`pushforwardFilter F U` agrees with `V` on `ℬ` if and only if `F '' A ∈ V` for all `A ∈ 𝒜 ∩ U`. -/
theorem pushforwardFilter_eqOn_iff_image_mem {𝒜 ℬ U V : Set (Set TotalTuringDegree)}
    {F : TotalTuringDegree → TotalTuringDegree}
    (hU : IsRelativeUltrafilter 𝒜 U) (hV : IsRelativeUltrafilter ℬ V)
    (hpre : ∀ B ∈ ℬ, F ⁻¹' B ∈ 𝒜) (himg : ∀ A ∈ 𝒜, F '' A ∈ ℬ)
    (hcompl_ℬ : ∀ B ∈ ℬ, Bᶜ ∈ ℬ) :
    (∀ B ∈ ℬ, B ∈ pushforwardFilter F U ↔ B ∈ V) ↔ ∀ A ∈ 𝒜, A ∈ U → F '' A ∈ V := by
  constructor
  · intro heq A hA hAU
    have hFA : F '' A ∈ ℬ := himg A hA
    have hpreFA : F ⁻¹' (F '' A) ∈ U :=
      hU.2.2.2.1 hA (hpre _ hFA) hAU (subset_preimage_image F A)
    exact (heq (F '' A) hFA).mp hpreFA
  · intro h
    have hfwd : ∀ B ∈ ℬ, F ⁻¹' B ∈ U → B ∈ V := fun B hB hpreB ↦
      hV.2.2.2.1 (himg _ (hpre B hB)) hB (h _ (hpre B hB) hpreB) (image_preimage_subset F B)
    intro B hB
    refine ⟨hfwd B hB, fun hBV ↦ ?_⟩
    by_contra hnot
    have hcomplU : F ⁻¹' Bᶜ ∈ U := by
      rw [preimage_compl]
      exact (hU.2.2.2.2 (F ⁻¹' B) (hpre B hB)).resolve_left hnot
    have hcomplV : Bᶜ ∈ V := hfwd Bᶜ (hcompl_ℬ B hB) hcomplU
    exact hV.2.1 (inter_compl_self B ▸ hV.2.2.1 hB (hcompl_ℬ B hB) hBV hcomplV)

private theorem preimage_mem_martinFilterDeg_of_isMeasurePreserving
    {f : (ℕ → Bool) → (ℕ → Bool)} (hinv : IsTuringInvariant f) (hmp : IsMeasurePreserving f)
    {A : Set TotalTuringDegree} (hA : A ∈ martinFilterDeg) :
    A ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg := by
  obtain ⟨d, hd⟩ := hA
  obtain ⟨a, rfl⟩ := degT_surjective d
  obtain ⟨b, hb⟩ := hmp a
  refine ⟨degT b, fun e he ↦ ?_⟩
  obtain ⟨x, rfl⟩ := degT_surjective e
  rw [mem_preimage, inducedDegFun_degT hinv]
  exact hd (hb x he)

private theorem isMeasurePreserving_iff_preserves_martinFilterDeg_on
    {ℬ : Set (Set TotalTuringDegree)} (hM : IsRelativeUltrafilter ℬ martinFilterDeg)
    (hcones : ∀ d : TotalTuringDegree, degCone d ∈ ℬ)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hinv : IsTuringInvariant f) :
    IsMeasurePreserving f ↔
      ∀ A ∈ ℬ, A ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg ↔ A ∈ martinFilterDeg := by
  constructor
  · intro hmp A hA
    refine ⟨fun hpre ↦ ?_, preimage_mem_martinFilterDeg_of_isMeasurePreserving hinv hmp⟩
    rcases hM.2.2.2.2 A hA with hAM | hAcM
    · exact hAM
    · exfalso
      obtain ⟨d₁, hd₁⟩ := hpre
      obtain ⟨d₂, hd₂⟩ := preimage_mem_martinFilterDeg_of_isMeasurePreserving hinv hmp hAcM
      have h1 : inducedDegFun f (supDeg d₁ d₂) ∈ A := hd₁ (le_supDeg_left d₁ d₂)
      have h2 : inducedDegFun f (supDeg d₁ d₂) ∈ Aᶜ := hd₂ (le_supDeg_right d₁ d₂)
      exact h2 h1
  · intro hpres a
    have hmem : degCone (degT a) ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg :=
      (hpres (degCone (degT a)) (hcones (degT a))).mpr (degCone_mem_martinFilterDeg (degT a))
    obtain ⟨d, hd⟩ := hmem
    obtain ⟨b, rfl⟩ := degT_surjective d
    refine ⟨b, fun x hx ↦ ?_⟩
    have hfx : inducedDegFun f (degT x) ∈ degCone (degT a) := hd hx
    rw [inducedDegFun_degT hinv] at hfx
    exact hfx

/-- **Proposition 5.7 (Borel)** (`main.tex:1425–1433`): unconditionally under standard Lean axioms,
a Turing-invariant function `f : 2^ω → 2^ω` is measure-preserving iff `inducedDegFun f` preserves
the Martin measure on `BorelDegSets`. -/
theorem isMeasurePreserving_iff_preserves_martinFilterDeg_borel
    {f : (ℕ → Bool) → (ℕ → Bool)} (hinv : IsTuringInvariant f) :
    IsMeasurePreserving f ↔
      ∀ A ∈ BorelDegSets,
        A ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg ↔ A ∈ martinFilterDeg :=
  isMeasurePreserving_iff_preserves_martinFilterDeg_on
    isRelativeUltrafilter_martinFilterDeg_borel isBorelDegSet_degCone hinv

/-- **Proposition 5.7 (Projective)** (`main.tex:1425–1433`): under
`Descriptive.ProjectiveDeterminacy`, a Turing-invariant function `f : 2^ω → 2^ω` is
measure-preserving iff `inducedDegFun f` preserves the Martin measure on `ProjectiveDegSets`. -/
theorem isMeasurePreserving_iff_preserves_martinFilterDeg_projective
    (hPD : ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)} (hinv : IsTuringInvariant f) :
    IsMeasurePreserving f ↔
      ∀ A ∈ ProjectiveDegSets,
        A ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg ↔ A ∈ martinFilterDeg :=
  isMeasurePreserving_iff_preserves_martinFilterDeg_on
    (isRelativeUltrafilter_martinFilterDeg_projective hPD) isProjectiveDegSet_degCone hinv

/-! ### 2. Section 5.2: Rudin–Keisler Order & Theorem 5.12 (`main.tex:1436–1492`) -/

/-- **Example 5.9** (`main.tex:1451–1453`): every principal ultrafilter `pure a` is Rudin–Keisler
below every ultrafilter `V` (delegating to `Ultrafilter.rudinKeislerLe_pure`). -/
theorem principal_rudinKeislerLe {α β : Type*} (a : α) (V : Ultrafilter β) :
    (pure a : Ultrafilter α).RudinKeislerLe V :=
  Ultrafilter.rudinKeislerLe_pure a V

/-- A relative ultrafilter `F` on `ℬ` is **principal** if it coincides on `ℬ` with the principal
ultrafilter concentrated at some total Turing degree `d`. -/
def IsPrincipalRelativeUltrafilter (ℬ F : Set (Set TotalTuringDegree)) : Prop :=
  ∃ d : TotalTuringDegree, ∀ A ∈ ℬ, A ∈ F ↔ d ∈ A

/-- Definitional unfolding of `IsPrincipalRelativeUltrafilter`. -/
theorem isPrincipalRelativeUltrafilter_def (ℬ F : Set (Set TotalTuringDegree)) :
    IsPrincipalRelativeUltrafilter ℬ F =
      ∃ d : TotalTuringDegree, ∀ A ∈ ℬ, A ∈ F ↔ d ∈ A := rfl

/-- The **relative Rudin–Keisler order** $U \le_{\mathrm{RK}} V$ on relative ultrafilters on `ℬ`
witnessed by degree functions in `ℱ`: some `F ∈ ℱ` pushes `V` forward to `U` on `ℬ`. -/
def RelativeRKBelow (ℬ : Set (Set TotalTuringDegree))
    (ℱ : Set (TotalTuringDegree → TotalTuringDegree))
    (U V : Set (Set TotalTuringDegree)) : Prop :=
  ∃ F ∈ ℱ, ∀ A ∈ ℬ, A ∈ U ↔ A ∈ pushforwardFilter F V

/-- Definitional unfolding of `RelativeRKBelow`. -/
theorem relativeRKBelow_def (ℬ : Set (Set TotalTuringDegree))
    (ℱ : Set (TotalTuringDegree → TotalTuringDegree))
    (U V : Set (Set TotalTuringDegree)) :
    RelativeRKBelow ℬ ℱ U V =
      ∃ F ∈ ℱ, ∀ A ∈ ℬ, A ∈ U ↔ A ∈ pushforwardFilter F V := rfl

/-- A function `F : D_T → D_T` on total Turing degrees is **projective** if its pullback relation
`{(x, y) | degT y = F (degT x)}` in `2^ω × 2^ω` is projective. -/
def ProjectiveDegFun (F : TotalTuringDegree → TotalTuringDegree) : Prop :=
  IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)}

/-- Definitional unfolding of `ProjectiveDegFun`. -/
theorem projectiveDegFun_def (F : TotalTuringDegree → TotalTuringDegree) :
    ProjectiveDegFun F =
      IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)} := rfl

/-- The degree function `inducedDegFun f` induced by a projective Turing-invariant `f : 2^ω → 2^ω`
is a `ProjectiveDegFun`. -/
theorem projectiveDegFun_inducedDegFun {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) :
    ProjectiveDegFun (inducedDegFun f) := by
  rw [projectiveDegFun_def]
  rw [isProjectiveFun_def] at hf
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = inducedDegFun f (degT p.1)} =
      {p : (ℕ → Bool) × (ℕ → Bool) | ∃ z : ℕ → Bool, (p, z) ∈
        ((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (q.1.1, q.2)) ⁻¹'
          {r | f r.1 = r.2}) ∩
        ((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (q.1.2, q.2)) ⁻¹'
          {r | turingEquiv r.1 r.2})} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, inducedDegFun_degT hinv, mem_inter_iff, mem_preimage,
      turingEquiv_def]
    exact ⟨fun h ↦ ⟨f x, rfl, h⟩, fun ⟨_, hz, hEq⟩ ↦ hz ▸ hEq⟩
  rw [hEq]
  exact isProjectiveSet_exists_polish' <| isProjectiveSet_inter'
    (hf.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    (isProjectiveSet_turingEquiv_prod.preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- Under `ProjectiveUniformization`, every `ProjectiveDegFun F` is induced by some projective
Turing-invariant function `f : 2^ω → 2^ω` (`main.tex:1485`). -/
theorem exists_projective_rep_of_projectiveDegFun (hUnif : ProjectiveUniformization)
    {F : TotalTuringDegree → TotalTuringDegree} (hF : ProjectiveDegFun F) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      IsProjectiveFun f ∧ IsTuringInvariant f ∧ inducedDegFun f = F := by
  have htot : ∀ x : ℕ → Bool, ∃ y : ℕ → Bool,
      (x, y) ∈ {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)} := fun x ↦ by
    obtain ⟨y, hy⟩ := degT_surjective (F (degT x))
    exact ⟨y, hy⟩
  obtain ⟨f, hf_proj, hf_spec⟩ := hUnif.exists_fun_cantor hF htot
  have hinv : IsTuringInvariant f := fun x y hxy ↦ by
    rw [turingEquiv_def] at hxy ⊢
    calc degT (f x) = F (degT x) := hf_spec x
      _ = F (degT y) := congrArg F hxy
      _ = degT (f y) := (hf_spec y).symm
  refine ⟨f, hf_proj, hinv, funext fun d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := degT_surjective d
  rw [inducedDegFun_degT hinv]
  exact hf_spec x

private theorem isProjectiveDegSet_preimage {F : TotalTuringDegree → TotalTuringDegree}
    (hF : ProjectiveDegFun F) {B : Set TotalTuringDegree} (hB : B ∈ ProjectiveDegSets) :
    F ⁻¹' B ∈ ProjectiveDegSets := by
  change IsProjectiveSet (degT ⁻¹' (F ⁻¹' B))
  have hEq : degT ⁻¹' (F ⁻¹' B) =
      {x : ℕ → Bool | ∃ y : ℕ → Bool, (x, y) ∈
        {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)} ∩
        (Prod.snd ⁻¹' (degT ⁻¹' B))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := degT_surjective (F (degT x))
      exact ⟨y, hy, hy.symm ▸ hx⟩
    · rintro ⟨y, hy, hyB⟩
      exact hy ▸ hyB
  rw [hEq]
  exact isProjectiveSet_exists_polish' (isProjectiveSet_inter' hF (hB.preimage continuous_snd))

private theorem isProjectiveDegSet_image {F : TotalTuringDegree → TotalTuringDegree}
    (hF : ProjectiveDegFun F) {A : Set TotalTuringDegree} (hA : A ∈ ProjectiveDegSets) :
    F '' A ∈ ProjectiveDegSets := by
  change IsProjectiveSet (degT ⁻¹' (F '' A))
  have hEq : degT ⁻¹' (F '' A) =
      {y : ℕ → Bool | ∃ x : ℕ → Bool, (y, x) ∈
        (Prod.swap ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)}) ∩
        (Prod.snd ⁻¹' (degT ⁻¹' A))} := by
    ext y
    simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_inter_iff, Prod.swap_prod_mk]
    constructor
    · rintro ⟨d, hdA, hdF⟩
      obtain ⟨x, rfl⟩ := degT_surjective d
      exact ⟨x, hdF.symm, hdA⟩
    · rintro ⟨x, hFx, hxA⟩
      exact ⟨degT x, hxA, hFx.symm⟩
  rw [hEq]
  exact isProjectiveSet_exists_polish'
    (isProjectiveSet_inter' (hF.preimage continuous_swap) (hA.preimage continuous_snd))

/-- **Proposition 5.7 (direct image characterization)** (`main.tex:1429`): under
`ProjectiveDeterminacy`, a projective Turing-invariant `f : 2^ω → 2^ω` is measure-preserving iff
`inducedDegFun f '' A ∈ martinFilterDeg` for every `A ∈ ProjectiveDegSets ∩ martinFilterDeg`
(proved via cofinality and `martin_cone_theorem_deg_projective` as in `main.tex:1429`). -/
theorem isMeasurePreserving_iff_image_mem_martinFilterDeg_projective
    (hPD : ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) :
    IsMeasurePreserving f ↔
      ∀ A ∈ ProjectiveDegSets, A ∈ martinFilterDeg →
        inducedDegFun f '' A ∈ martinFilterDeg := by
  have hF : ProjectiveDegFun (inducedDegFun f) := projectiveDegFun_inducedDegFun hf hinv
  constructor
  · intro hmp A hA ⟨d₀, hd₀⟩
    have hcof : IsCofinalDeg (inducedDegFun f '' A) := fun a_deg ↦ by
      obtain ⟨a, rfl⟩ := degT_surjective a_deg
      obtain ⟨b, hb⟩ := hmp a
      let e : TotalTuringDegree := supDeg d₀ (degT b)
      have heA : e ∈ A := hd₀ (le_supDeg_left d₀ (degT b))
      obtain ⟨x, hx⟩ := degT_surjective e
      refine ⟨inducedDegFun f e, ⟨e, heA, rfl⟩, ?_⟩
      rw [← hx, inducedDegFun_degT hinv]
      exact hb x (by rw [turingLe_def]; exact hx.symm ▸ le_supDeg_right d₀ (degT b))
    rcases martin_cone_theorem_deg_projective hPD (isProjectiveDegSet_image hF hA) with
      hcone | hcompl
    · exact hcone
    · exfalso
      obtain ⟨d, hd⟩ := hcompl
      obtain ⟨e, heimg, hde⟩ := hcof d
      exact hd hde heimg
  · intro himg
    rw [isMeasurePreserving_iff_preserves_martinFilterDeg_projective hPD hinv]
    exact (pushforwardFilter_eqOn_iff_image_mem
      (isRelativeUltrafilter_martinFilterDeg_projective hPD)
      (isRelativeUltrafilter_martinFilterDeg_projective hPD)
      (fun _ hB ↦ isProjectiveDegSet_preimage hF hB)
      (fun _ hA ↦ isProjectiveDegSet_image hF hA)
      (fun _ hB ↦ isProjectiveDegSet_compl hB)).mpr himg

/-- **Part 1 of Martin's Conjecture** restricted to a class `𝒞` of functions `2^ω → 2^ω`: every
Turing-invariant `f ∈ 𝒞` is either constant on a cone or above the identity on a cone. -/
def MartinsConjecturePart1On (𝒞 : Set ((ℕ → Bool) → (ℕ → Bool))) : Prop :=
  ∀ f ∈ 𝒞, IsTuringInvariant f → IsConstOnCone f ∨ IsAboveIdOnCone f

/-- Definitional unfolding of `MartinsConjecturePart1On`. -/
theorem martinsConjecturePart1On_def (𝒞 : Set ((ℕ → Bool) → (ℕ → Bool))) :
    MartinsConjecturePart1On 𝒞 =
      ∀ f ∈ 𝒞, IsTuringInvariant f → IsConstOnCone f ∨ IsAboveIdOnCone f := rfl

/-- First bullet of the proof of Theorem 5.12 (`main.tex:1487`): for Turing-invariant `f`, `f` is
constant on a cone iff `pushforwardFilter (inducedDegFun f) martinFilterDeg` is principal on
`ProjectiveDegSets`. -/
theorem isConstOnCone_iff_pushforward_isPrincipal_projective
    {f : (ℕ → Bool) → (ℕ → Bool)} (hinv : IsTuringInvariant f) :
    IsConstOnCone f ↔
      IsPrincipalRelativeUltrafilter ProjectiveDegSets
        (pushforwardFilter (inducedDegFun f) martinFilterDeg) := by
  constructor
  · rintro ⟨c, a, ha⟩
    refine ⟨degT c, fun A _ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨e, he⟩
      obtain ⟨b, rfl⟩ := degT_surjective e
      have hmem : inducedDegFun f (degT (turingJoin a b)) ∈ A :=
        he (turingLe_turingJoin_right a b)
      rw [inducedDegFun_degT hinv] at hmem
      have hEq : degT (f (turingJoin a b)) = degT c := ha _ (turingLe_turingJoin_left a b)
      rwa [hEq] at hmem
    · intro hcA
      refine ⟨degT a, fun e he ↦ ?_⟩
      obtain ⟨x, rfl⟩ := degT_surjective e
      rw [mem_preimage, inducedDegFun_degT hinv]
      have hEq : degT (f x) = degT c := ha x he
      rwa [hEq]
  · rintro ⟨d, hd⟩
    obtain ⟨c, rfl⟩ := degT_surjective d
    have hpre : ({degT c} : Set TotalTuringDegree) ∈
        pushforwardFilter (inducedDegFun f) martinFilterDeg :=
      (hd {degT c} (isProjectiveDegSet_singleton (degT c))).mpr (mem_singleton (degT c))
    obtain ⟨e, he⟩ := hpre
    obtain ⟨a, rfl⟩ := degT_surjective e
    refine ⟨c, a, fun x hx ↦ ?_⟩
    have hmem : inducedDegFun f (degT x) ∈ ({degT c} : Set TotalTuringDegree) := he hx
    rw [inducedDegFun_degT hinv, mem_singleton_iff] at hmem
    exact hmem

/-- Second bullet of the proof of Theorem 5.12 (`main.tex:1488`): under `ProjectiveDeterminacy`,
a projective Turing-invariant `f` is above the identity on a cone iff
`pushforwardFilter (inducedDegFun f) martinFilterDeg` agrees with `martinFilterDeg` on
`ProjectiveDegSets`. -/
theorem isAboveIdOnCone_iff_pushforward_eq_martin_projective
    (hPD : ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) :
    IsAboveIdOnCone f ↔
      ∀ A ∈ ProjectiveDegSets,
        A ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg ↔ A ∈ martinFilterDeg := by
  have hmp_iff : IsAboveIdOnCone f ↔ IsMeasurePreserving f :=
    ⟨IsAboveIdOnCone.isMeasurePreserving, part1_measurePreserving_projective hPD hf hinv⟩
  exact hmp_iff.trans (isMeasurePreserving_iff_preserves_martinFilterDeg_projective hPD hinv)

/-- **Theorem 5.12** (`thm:ultra_rk`, `main.tex:1477–1491`, real-function form under
`ProjectiveDeterminacy` alone): Part 1 of Martin's Conjecture for projective functions is
equivalent to the statement that no nonprincipal relative ultrafilter `V` on `ProjectiveDegSets`
other than `martinFilterDeg` lies Rudin–Keisler below `martinFilterDeg` via a map induced by a
projective Turing-invariant real function. -/
theorem martinsConjecturePart1_projective_iff_rk_minimal (hPD : ProjectiveDeterminacy) :
    MartinsConjecturePart1On {f | IsProjectiveFun f} ↔
      ∀ V : Set (Set TotalTuringDegree),
        IsRelativeUltrafilter ProjectiveDegSets V →
        ¬ IsPrincipalRelativeUltrafilter ProjectiveDegSets V →
        RelativeRKBelow ProjectiveDegSets
          {F | ∃ f, IsProjectiveFun f ∧ IsTuringInvariant f ∧ inducedDegFun f = F}
          V martinFilterDeg →
        ∀ A ∈ ProjectiveDegSets, A ∈ V ↔ A ∈ martinFilterDeg := by
  constructor
  · intro hMC V _ hV_np ⟨_, ⟨f, hf, hinv, rfl⟩, hVeq⟩
    rcases hMC f hf hinv with hconst | habove
    · exfalso
      obtain ⟨d, hd⟩ := (isConstOnCone_iff_pushforward_isPrincipal_projective hinv).mp hconst
      exact hV_np ⟨d, fun A hA ↦ (hVeq A hA).trans (hd A hA)⟩
    · have hpush := (isAboveIdOnCone_iff_pushforward_eq_martin_projective hPD hf hinv).mp habove
      exact fun A hA ↦ (hVeq A hA).trans (hpush A hA)
  · intro hRK f hf hinv
    let V := pushforwardFilter (inducedDegFun f) martinFilterDeg
    have hF : ProjectiveDegFun (inducedDegFun f) := projectiveDegFun_inducedDegFun hf hinv
    have hV_uf : IsRelativeUltrafilter ProjectiveDegSets V :=
      isRelativeUltrafilter_pushforwardFilter
        (isRelativeUltrafilter_martinFilterDeg_projective hPD)
        (fun _ hB ↦ isProjectiveDegSet_preimage hF hB)
    have hV_rk : RelativeRKBelow ProjectiveDegSets
        {F | ∃ g, IsProjectiveFun g ∧ IsTuringInvariant g ∧ inducedDegFun g = F}
        V martinFilterDeg :=
      ⟨inducedDegFun f, ⟨f, hf, hinv, rfl⟩, fun _ _ ↦ Iff.rfl⟩
    by_cases hprin : IsPrincipalRelativeUltrafilter ProjectiveDegSets V
    · exact Or.inl ((isConstOnCone_iff_pushforward_isPrincipal_projective hinv).mpr hprin)
    · exact Or.inr ((isAboveIdOnCone_iff_pushforward_eq_martin_projective hPD hf hinv).mpr
        (hRK V hV_uf hprin hV_rk))

/-- **Theorem 5.12** (`thm:ultra_rk`, `main.tex:1477–1491`, degree-function form under
`ProjectiveDeterminacy` + `ProjectiveUniformization`): Part 1 of Martin's Conjecture for projective
functions is equivalent to saying that every nonprincipal relative ultrafilter `V` on
`ProjectiveDegSets` with `RelativeRKBelow ProjectiveDegSets {F | ProjectiveDegFun F} V
martinFilterDeg` coincides with `martinFilterDeg` on `ProjectiveDegSets`. -/
theorem martinsConjecturePart1_projective_iff_rk_minimal_of_unif
    (hPD : ProjectiveDeterminacy) (hUnif : ProjectiveUniformization) :
    MartinsConjecturePart1On {f | IsProjectiveFun f} ↔
      ∀ V : Set (Set TotalTuringDegree),
        IsRelativeUltrafilter ProjectiveDegSets V →
        ¬ IsPrincipalRelativeUltrafilter ProjectiveDegSets V →
        RelativeRKBelow ProjectiveDegSets {F | ProjectiveDegFun F} V martinFilterDeg →
        ∀ A ∈ ProjectiveDegSets, A ∈ V ↔ A ∈ martinFilterDeg := by
  have hFunEq :
      ({F : TotalTuringDegree → TotalTuringDegree |
          ∃ f, IsProjectiveFun f ∧ IsTuringInvariant f ∧ inducedDegFun f = F}) =
        {F : TotalTuringDegree → TotalTuringDegree | ProjectiveDegFun F} := by
    ext F
    exact ⟨fun ⟨_, hf, hinv, hEq⟩ ↦ hEq ▸ projectiveDegFun_inducedDegFun hf hinv,
      exists_projective_rep_of_projectiveDegFun hUnif⟩
  rw [← hFunEq]
  exact martinsConjecturePart1_projective_iff_rk_minimal hPD

/-! ### 3. Section 5.3: Theorems 5.19 & 5.20 ($U_M \nleq_{RK} U_L$ and $U_M \nleq_{RK} U_B$) -/

/-- Church–Kleene $\omega_1^{\mathbf{d}}$ as a map `TotalTuringDegree → ω₁` (`main.tex:1626`). -/
noncomputable def omega1CKDeg (d : TotalTuringDegree) :
    Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  ⟨omega1CK (degT_surjective d).choose, omega1CK_lt_omega1 _⟩

/-- Definitional unfolding of `omega1CKDeg`. -/
theorem omega1CKDeg_def (d : TotalTuringDegree) :
    omega1CKDeg d = ⟨omega1CK (degT_surjective d).choose, omega1CK_lt_omega1 _⟩ := rfl

/-- Evaluating `omega1CKDeg` at `degT x` yields `⟨omega1CK x, omega1CK_lt_omega1 x⟩`. -/
theorem omega1CKDeg_degT (x : ℕ → Bool) :
    omega1CKDeg (degT x) = ⟨omega1CK x, omega1CK_lt_omega1 x⟩ :=
  Subtype.ext (isOrdinalInvariant_omega1CK (degT_surjective (degT x)).choose_spec)

private theorem omega1CKDeg_mono {d₁ d₂ : TotalTuringDegree} (h : d₁ ≤ d₂) :
    omega1CKDeg d₁ ≤ omega1CKDeg d₂ := by
  obtain ⟨x, rfl⟩ := degT_surjective d₁
  obtain ⟨y, rfl⟩ := degT_surjective d₂
  change (omega1CKDeg (degT x)).1 ≤ (omega1CKDeg (degT y)).1
  rw [omega1CKDeg_degT, omega1CKDeg_degT]
  exact omega1CK_mono h

private theorem isProjectiveSet_omega1CKDeg_comp_fiber
    {F : TotalTuringDegree → TotalTuringDegree} (hF : ProjectiveDegFun F)
    (α : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    IsProjectiveSet (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α}) := by
  have hEq : ((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α} =
      {x : ℕ → Bool | ∃ y : ℕ → Bool, (x, y) ∈
        {p : (ℕ → Bool) × (ℕ → Bool) | degT p.2 = F (degT p.1)} ∩
        (Prod.snd ⁻¹' {y : ℕ → Bool | omega1CK y = α.1})} := by
    ext x
    simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := degT_surjective (F (degT x))
      refine ⟨y, hy, ?_⟩
      have hsub : omega1CKDeg (degT y) = α := hy.symm ▸ hx
      rw [omega1CKDeg_degT] at hsub
      exact congrArg Subtype.val hsub
    · rintro ⟨y, hy, hyα⟩
      rw [← hy, omega1CKDeg_degT]
      exact Subtype.ext hyα
  rw [hEq]
  exact isProjectiveSet_exists_polish' <|
    isProjectiveSet_inter' hF ((isProjectiveSet_omega1CK_eq α.1).preimage continuous_snd)

private theorem isProjectiveSet_omega1CKDeg_comp_le
    {F : TotalTuringDegree → TotalTuringDegree} (hF : ProjectiveDegFun F) :
    IsProjectiveSet
      {p : (ℕ → Bool) × (ℕ → Bool) | omega1CKDeg (F (degT p.1)) ≤ omega1CKDeg (F (degT p.2))} := by
  let RelF : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | degT p.2 = F (degT p.1)}
  have hEq :
      {p : (ℕ → Bool) × (ℕ → Bool) | omega1CKDeg (F (degT p.1)) ≤ omega1CKDeg (F (degT p.2))} =
      {p : (ℕ → Bool) × (ℕ → Bool) | ∃ q : (ℕ → Bool) × (ℕ → Bool), (p, q) ∈
        (((fun r : ((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → Bool) × (ℕ → Bool)) ↦ (r.1.1, r.2.1)) ⁻¹'
            RelF) ∩
         ((fun r : ((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → Bool) × (ℕ → Bool)) ↦ (r.1.2, r.2.2)) ⁻¹'
            RelF)) ∩
        (Prod.snd ⁻¹' {q : (ℕ → Bool) × (ℕ → Bool) | omega1CK q.1 ≤ omega1CK q.2})} := by
    ext ⟨x₁, x₂⟩
    simp only [RelF, mem_ofPred_eq, mem_inter_iff, mem_preimage, Prod.exists]
    constructor
    · intro hle
      obtain ⟨y₁, hy₁⟩ := degT_surjective (F (degT x₁))
      obtain ⟨y₂, hy₂⟩ := degT_surjective (F (degT x₂))
      refine ⟨y₁, y₂, ⟨hy₁, hy₂⟩, ?_⟩
      change (omega1CKDeg (F (degT x₁))).1 ≤ (omega1CKDeg (F (degT x₂))).1 at hle
      rw [← hy₁, ← hy₂, omega1CKDeg_degT, omega1CKDeg_degT] at hle
      exact hle
    · rintro ⟨y₁, y₂, ⟨hy₁, hy₂⟩, hle⟩
      change (omega1CKDeg (F (degT x₁))).1 ≤ (omega1CKDeg (F (degT x₂))).1
      rw [← hy₁, ← hy₂, omega1CKDeg_degT, omega1CKDeg_degT]
      exact hle
  rw [hEq]
  exact isProjectiveSet_exists_polish' <| isProjectiveSet_inter'
    (isProjectiveSet_inter'
      (hF.preimage
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (hF.preimage
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
    (isProjectiveSet_omega1CK_le.preimage continuous_snd)

/-- **Theorem 5.19 (null-measurable form)** (`thm:ultra_lebesgue`, `main.tex:1618–1632`): no
function `F : D_T → D_T` whose composition `omega1CKDeg ∘ F ∘ degT` has null-measurable fibers and
null-measurable order relation pulls every Turing cone back into `lebesgueFilterDeg` ($U_L$). -/
theorem not_lebesgue_pushforward_cones_of_nullMeasurable
    {F : TotalTuringDegree → TotalTuringDegree}
    (hF_fib : ∀ α : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord,
      NullMeasurableSet (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α}) cantorMeasure)
    (hF_rel : NullMeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | omega1CKDeg (F (degT p.1)) ≤ omega1CKDeg (F (degT p.2))}
      (cantorMeasure.prod cantorMeasure)) :
    ¬ ∀ d : TotalTuringDegree, F ⁻¹' degCone d ∈ lebesgueFilterDeg := by
  intro hcones
  obtain ⟨α, hα⟩ :=
    exists_mem_lebesgueFilterDeg_fiber_of_to_omega1 (F := omega1CKDeg ∘ F) hF_fib hF_rel
  obtain ⟨x, hx⟩ := exists_lt_omega1CK α.1 α.2
  have hcone : cantorMeasure (degT ⁻¹' (F ⁻¹' degCone (degT x))) = 1 := hcones (degT x)
  have hsub : degT ⁻¹' (F ⁻¹' degCone (degT x)) ⊆ (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α})ᶜ := by
    intro y hy hya
    have hle : omega1CKDeg (degT x) ≤ omega1CKDeg (F (degT y)) := omega1CKDeg_mono hy
    have heq : omega1CKDeg (F (degT y)) = α := hya
    change (omega1CKDeg (degT x)).1 ≤ (omega1CKDeg (F (degT y))).1 at hle
    rw [omega1CKDeg_degT, heq] at hle
    exact hx.not_ge hle
  have hAc : cantorMeasure (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α})ᶜ = 0 := by
    rw [measure_compl₀ (hF_fib α) (measure_ne_top _ _), measure_univ]
    have hα' : cantorMeasure (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α}) = 1 := hα
    rw [hα', tsub_self]
  have hle0 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = cantorMeasure (degT ⁻¹' (F ⁻¹' degCone (degT x))) := hcone.symm
      _ ≤ cantorMeasure (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α})ᶜ := measure_mono hsub
      _ = 0 := hAc
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle0)

private theorem not_rkBelow_martin_lebesgue_of_cones_mem (hPD : ProjectiveDeterminacy)
    {ℬ : Set (Set TotalTuringDegree)} (hcones : ∀ d : TotalTuringDegree, degCone d ∈ ℬ) :
    ¬ RelativeRKBelow ℬ {F | ProjectiveDegFun F} martinFilterDeg lebesgueFilterDeg := by
  rintro ⟨F, hF, hEq⟩
  refine not_lebesgue_pushforward_cones_of_nullMeasurable
    (fun α ↦ nullMeasurableSet_of_projectiveDeterminacy hPD
      (isProjectiveSet_omega1CKDeg_comp_fiber hF α))
    (nullMeasurableSet_prod_of_projectiveDeterminacy hPD
      (isProjectiveSet_omega1CKDeg_comp_le hF))
    fun d ↦ (hEq (degCone d) (hcones d)).mp (degCone_mem_martinFilterDeg d)

/-- **Theorem 5.19** (`thm:ultra_lebesgue`, `main.tex:1618–1632`, Borel sets): under
`ProjectiveDeterminacy`, the Lebesgue ultrafilter is not Rudin–Keisler above the Martin measure
via any `ProjectiveDegFun` ($U_M \nleq_{RK} U_L$ on `BorelDegSets`). -/
theorem not_rkBelow_martin_lebesgue_projective (hPD : ProjectiveDeterminacy) :
    ¬ RelativeRKBelow BorelDegSets {F | ProjectiveDegFun F} martinFilterDeg lebesgueFilterDeg :=
  not_rkBelow_martin_lebesgue_of_cones_mem hPD isBorelDegSet_degCone

/-- **Theorem 5.19** (`thm:ultra_lebesgue`, `main.tex:1618–1632`, Projective sets): under
`ProjectiveDeterminacy`, $U_M \nleq_{RK} U_L$ on `ProjectiveDegSets` via any `ProjectiveDegFun`. -/
theorem not_rkBelow_martin_lebesgue_projectiveSets (hPD : ProjectiveDeterminacy) :
    ¬ RelativeRKBelow ProjectiveDegSets {F | ProjectiveDegFun F}
      martinFilterDeg lebesgueFilterDeg :=
  not_rkBelow_martin_lebesgue_of_cones_mem hPD isProjectiveDegSet_degCone

/-- **Theorem 5.20 (Baire-measurable form)** (`thm:ultra_baire`, `main.tex:1634–1641`): no function
`F : D_T → D_T` whose composition `omega1CKDeg ∘ F ∘ degT` has Baire-measurable fibers and order
relation pulls every Turing cone back into `baireFilterDeg` ($U_B$). -/
theorem not_baire_pushforward_cones_of_baireMeasurable
    {F : TotalTuringDegree → TotalTuringDegree}
    (hF_fib : ∀ α : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord,
      BaireMeasurableSet (((omega1CKDeg ∘ F) ∘ degT) ⁻¹' {α}))
    (hF_rel : BaireMeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | omega1CKDeg (F (degT p.1)) ≤ omega1CKDeg (F (degT p.2))}) :
    ¬ ∀ d : TotalTuringDegree, F ⁻¹' degCone d ∈ baireFilterDeg := by
  intro hcones
  obtain ⟨α, hα⟩ :=
    exists_mem_baireFilterDeg_fiber_of_to_omega1 (F := omega1CKDeg ∘ F) hF_fib hF_rel
  obtain ⟨x, hx⟩ := exists_lt_omega1CK α.1 α.2
  have hcone : degT ⁻¹' (F ⁻¹' degCone (degT x)) ∈ residual (ℕ → Bool) := hcones (degT x)
  have hfib : degT ⁻¹' ((omega1CKDeg ∘ F) ⁻¹' {α}) ∈ residual (ℕ → Bool) := hα
  have hemp : (∅ : Set (ℕ → Bool)) ∈ residual (ℕ → Bool) := by
    refine Filter.mem_of_superset (Filter.inter_mem hcone hfib) ?_
    rintro y ⟨hy_cone, hy_fib⟩
    have hle : omega1CKDeg (degT x) ≤ omega1CKDeg (F (degT y)) := omega1CKDeg_mono hy_cone
    have heq : omega1CKDeg (F (degT y)) = α := hy_fib
    change (omega1CKDeg (degT x)).1 ≤ (omega1CKDeg (F (degT y))).1 at hle
    rw [omega1CKDeg_degT, heq] at hle
    exact hx.not_ge hle
  exact not_nonempty_empty (dense_of_mem_residual hemp).nonempty

private theorem not_rkBelow_martin_baire_of_cones_mem (hPD : ProjectiveDeterminacy)
    {ℬ : Set (Set TotalTuringDegree)} (hcones : ∀ d : TotalTuringDegree, degCone d ∈ ℬ) :
    ¬ RelativeRKBelow ℬ {F | ProjectiveDegFun F} martinFilterDeg baireFilterDeg := by
  rintro ⟨F, hF, hEq⟩
  refine not_baire_pushforward_cones_of_baireMeasurable
    (fun α ↦ baireMeasurableSet_of_projectiveDeterminacy hPD
      (isProjectiveSet_omega1CKDeg_comp_fiber hF α))
    (baireMeasurableSet_prod_of_projectiveDeterminacy hPD
      (isProjectiveSet_omega1CKDeg_comp_le hF))
    fun d ↦ (hEq (degCone d) (hcones d)).mp (degCone_mem_martinFilterDeg d)

/-- **Theorem 5.20** (`thm:ultra_baire`, `main.tex:1634–1641`, Borel sets): under
`ProjectiveDeterminacy`, the Baire ultrafilter is not Rudin–Keisler above the Martin measure via
any `ProjectiveDegFun` ($U_M \nleq_{RK} U_B$ on `BorelDegSets`). -/
theorem not_rkBelow_martin_baire_projective (hPD : ProjectiveDeterminacy) :
    ¬ RelativeRKBelow BorelDegSets {F | ProjectiveDegFun F} martinFilterDeg baireFilterDeg :=
  not_rkBelow_martin_baire_of_cones_mem hPD isBorelDegSet_degCone

/-- **Theorem 5.20** (`thm:ultra_baire`, `main.tex:1634–1641`, Projective sets): under
`ProjectiveDeterminacy`, $U_M \nleq_{RK} U_B$ on `ProjectiveDegSets` via any `ProjectiveDegFun`. -/
theorem not_rkBelow_martin_baire_projectiveSets (hPD : ProjectiveDeterminacy) :
    ¬ RelativeRKBelow ProjectiveDegSets {F | ProjectiveDegFun F}
      martinFilterDeg baireFilterDeg :=
  not_rkBelow_martin_baire_of_cones_mem hPD isProjectiveDegSet_degCone

/-! ### 4. Section 5.4: Characterization of $U_M$ & Almost Order-Preserving Functions -/

/-- **Proposition 5.21** (`prop:mp_equalsmartin`, `main.tex:1656–1681`, relative ultrafilter form):
if `V` is a nonprincipal, countably complete relative ultrafilter on `ℬ` (where `ℬ` is closed under
complements, contains all singletons and cones, and supports `martinFilterDeg` as a relative
ultrafilter) such that `A = {d | degCone d ∈ V}` lies in `ℬ ∩ V` and `degT ⁻¹' A` satisfies the
perfect-set dichotomy, then `V` coincides with `martinFilterDeg` on `ℬ`. -/
theorem eq_martinFilterDeg_of_cones_mem {ℬ V : Set (Set TotalTuringDegree)}
    (hM : IsRelativeUltrafilter ℬ martinFilterDeg)
    (hV : IsRelativeUltrafilter ℬ V) (hcc : IsCountablyCompleteOn ℬ V)
    (hnp : ¬ IsPrincipalRelativeUltrafilter ℬ V)
    (hcompl : ∀ B ∈ ℬ, Bᶜ ∈ ℬ)
    (hsing : ∀ d : TotalTuringDegree, ({d} : Set TotalTuringDegree) ∈ ℬ)
    (hcones : ∀ d : TotalTuringDegree, degCone d ∈ ℬ)
    (hA_mem_ℬ : {d : TotalTuringDegree | degCone d ∈ V} ∈ ℬ)
    (hA_mem_V : {d : TotalTuringDegree | degCone d ∈ V} ∈ V)
    (hpst : (degT ⁻¹' {d : TotalTuringDegree | degCone d ∈ V}).Countable ∨
      ∃ P ⊆ degT ⁻¹' {d : TotalTuringDegree | degCone d ∈ V}, Perfect P ∧ P.Nonempty) :
    ∀ B ∈ ℬ, B ∈ V ↔ B ∈ martinFilterDeg := by
  let A : Set TotalTuringDegree := {d : TotalTuringDegree | degCone d ∈ V}
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hV.2.1 (hemp ▸ hA_mem_V)
  have hsing_notMem : ∀ d : TotalTuringDegree, ({d} : Set TotalTuringDegree) ∉ V := by
    intro d hdV
    refine hnp ⟨d, fun B hB ↦ ⟨fun hBV ↦ ?_, fun hdB ↦
      hV.2.2.2.1 (hsing d) hB hdV (singleton_subset_iff.mpr hdB)⟩⟩
    by_contra hdnotB
    have hemp : B ∩ {d} = ∅ := by
      ext e; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨heB, rfl⟩; exact hdnotB heB
    exact hV.2.1 (hemp ▸ hV.2.2.1 hB (hsing d) hBV hdV)
  have hA_uncnt : ¬ A.Countable := by
    intro hAcnt
    obtain ⟨e, he⟩ := hAcnt.exists_eq_range hAne
    let C : ℕ → Set TotalTuringDegree := fun n ↦ match n with | 0 => A | k + 1 => ({e k})ᶜ
    have hC : ∀ n : ℕ, C n ∈ ℬ ∧ C n ∈ V := fun n ↦ by
      cases n with
      | zero => exact ⟨hA_mem_ℬ, hA_mem_V⟩
      | succ k =>
        exact ⟨hcompl _ (hsing (e k)),
          (hV.2.2.2.2 {e k} (hsing (e k))).resolve_left (hsing_notMem (e k))⟩
    have hemp : (⋂ n : ℕ, C n) = ∅ := by
      ext d
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases hdA : d ∈ A
      · rw [he] at hdA
        obtain ⟨k, rfl⟩ := hdA
        exact ⟨k + 1, by simp [C]⟩
      · exact ⟨0, hdA⟩
    exact hV.2.1 (hemp ▸ hcc C hC)
  have hAtilde_uncnt : ¬ (degT ⁻¹' A).Countable := fun hcnt ↦ by
    have himg : degT '' (degT ⁻¹' A) = A := image_preimage_eq A degT_surjective
    exact hA_uncnt (himg ▸ hcnt.image degT)
  have hAtilde_dir : IsCountablyDirected (degT ⁻¹' A) := by
    intro B hBsub hBcnt
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · obtain ⟨d, hdA⟩ := hAne
      obtain ⟨x, rfl⟩ := degT_surjective d
      exact ⟨x, hdA, fun _ h ↦ h.elim⟩
    · obtain ⟨seq, rfl⟩ := hBcnt.exists_eq_range hBne
      let C : ℕ → Set TotalTuringDegree :=
        fun n ↦ match n with | 0 => A | k + 1 => degCone (degT (seq k))
      have hC : ∀ n : ℕ, C n ∈ ℬ ∧ C n ∈ V := fun n ↦ by
        cases n with
        | zero => exact ⟨hA_mem_ℬ, hA_mem_V⟩
        | succ k => exact ⟨hcones _, hBsub (mem_range_self k)⟩
      have hI_ne : (⋂ n : ℕ, C n).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hV.2.1 (hemp ▸ hcc C hC)
      obtain ⟨d, hdI⟩ := hI_ne
      obtain ⟨x, rfl⟩ := degT_surjective d
      refine ⟨x, mem_iInter.mp hdI 0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact mem_iInter.mp hdI (k + 1)
  obtain ⟨P, hPsub, hP, hPne⟩ := hpst.resolve_left hAtilde_uncnt
  have hcof : IsCofinal (degT ⁻¹' A) :=
    isCofinal_of_isCountablyDirected_of_perfect_subset hAtilde_dir hPsub hP hPne
  have hall_cones : ∀ d : TotalTuringDegree, degCone d ∈ V := fun d ↦ by
    obtain ⟨a, rfl⟩ := degT_surjective d
    obtain ⟨x, hxA, hax⟩ := hcof a
    exact hV.2.2.2.1 (hcones (degT x)) (hcones (degT a)) hxA
      (fun _ he ↦ le_trans hax he)
  have hM_sub_V : ∀ B ∈ ℬ, B ∈ martinFilterDeg → B ∈ V := fun B hB ⟨d, hd⟩ ↦
    hV.2.2.2.1 (hcones d) hB (hall_cones d) hd
  intro B hB
  refine ⟨fun hBV ↦ ?_, hM_sub_V B hB⟩
  rcases hM.2.2.2.2 B hB with hBM | hBcM
  · exact hBM
  · exfalso
    have hBcV : Bᶜ ∈ V := hM_sub_V Bᶜ (hcompl B hB) hBcM
    exact hV.2.1 (inter_compl_self B ▸ hV.2.2.1 hB (hcompl B hB) hBV hBcV)

/-- **Proposition 5.21 (Projective form)** (`prop:mp_equalsmartin`, `main.tex:1656–1681`): under
`ProjectiveDeterminacy`, if `V` is a nonprincipal, countably complete relative ultrafilter on
`ProjectiveDegSets` such that `{d | degCone d ∈ V}` lies in `ProjectiveDegSets ∩ V`, then `V`
coincides with `martinFilterDeg` on `ProjectiveDegSets`. -/
theorem eq_martinFilterDeg_of_cones_mem_projective (hPD : ProjectiveDeterminacy)
    {V : Set (Set TotalTuringDegree)}
    (hV : IsRelativeUltrafilter ProjectiveDegSets V)
    (hcc : IsCountablyCompleteOn ProjectiveDegSets V)
    (hnp : ¬ IsPrincipalRelativeUltrafilter ProjectiveDegSets V)
    (hA_proj : {d : TotalTuringDegree | degCone d ∈ V} ∈ ProjectiveDegSets)
    (hA_mem : {d : TotalTuringDegree | degCone d ∈ V} ∈ V) :
    ∀ B ∈ ProjectiveDegSets, B ∈ V ↔ B ∈ martinFilterDeg :=
  eq_martinFilterDeg_of_cones_mem
    (isRelativeUltrafilter_martinFilterDeg_projective hPD) hV hcc hnp
    (fun _ hB ↦ isProjectiveDegSet_compl hB) isProjectiveDegSet_singleton
    isProjectiveDegSet_degCone hA_proj hA_mem
    (countable_or_exists_perfect_subset_of_isProjectiveSet hPD hA_proj)

private theorem isProjectiveDegSet_cones_mem_pushforward {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) :
    {d : TotalTuringDegree |
      degCone d ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg} ∈ ProjectiveDegSets := by
  change IsProjectiveSet
    (degT ⁻¹' {d : TotalTuringDegree |
      degCone d ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg})
  rw [isProjectiveFun_def] at hf
  have hle_fun : IsProjectiveSet {q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) |
      turingLe q.1.1 (f q.2)} := by
    have hEq : {q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) | turingLe q.1.1 (f q.2)} =
        {q | ∃ w : ℕ → Bool, (q, w) ∈
          ((fun r : (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool) ↦ (r.1.2, r.2)) ⁻¹'
            {p | f p.1 = p.2}) ∩
          ((fun r : (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) × (ℕ → Bool) ↦
              (r.1.1.1, r.2)) ⁻¹' {p | turingLe p.1 p.2})} := by
      ext ⟨⟨x, b⟩, y⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun h ↦ ⟨f y, rfl, h⟩, fun ⟨_, hw, hle⟩ ↦ hw ▸ hle⟩
    rw [hEq]
    exact isProjectiveSet_exists_polish' <| isProjectiveSet_inter'
      (hf.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      (isProjectiveSet_turingLe_prod'.preimage
        ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
  let B : Set (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool)) :=
    ((fun q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) ↦ (q.1.2, q.2)) ⁻¹'
      {p | turingLe p.1 p.2}ᶜ) ∪
    {q : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → Bool) | turingLe q.1.1 (f q.2)}
  have hB : IsProjectiveSet B := isProjectiveSet_union'
    ((isProjectiveSet_compl' isProjectiveSet_turingLe_prod').preimage
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    hle_fun
  have hEq :
      degT ⁻¹' {d : TotalTuringDegree |
        degCone d ∈ pushforwardFilter (inducedDegFun f) martinFilterDeg} =
      {x : ℕ → Bool | ∃ b : ℕ → Bool, (x, b) ∈ {p | ∀ y : ℕ → Bool, (p, y) ∈ B}} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_pushforwardFilter_iff, mem_martinFilterDeg_iff,
      B, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨b, rfl⟩ := degT_surjective d
      refine ⟨b, fun y ↦ ?_⟩
      by_cases hby : turingLe b y
      · right
        have hmem : inducedDegFun f (degT y) ∈ degCone (degT x) := hd hby
        rw [inducedDegFun_degT hinv] at hmem
        exact hmem
      · exact Or.inl hby
    · rintro ⟨b, hb⟩
      refine ⟨degT b, fun e he ↦ ?_⟩
      obtain ⟨y, rfl⟩ := degT_surjective e
      rw [mem_preimage, inducedDegFun_degT hinv]
      rcases hb y with hnot | hle
      · exact absurd he hnot
      · exact hle
  rw [hEq]
  exact isProjectiveSet_exists_polish' (isProjectiveSet_forall_polish' hB)

/-- **Corollary 5.23 (reduction to measure-preserving)** (`main.tex:1692–1700`): under
`ProjectiveDeterminacy`, every projective Turing-invariant almost order-preserving function
`f : 2^ω → 2^ω` is either constant on a cone or measure-preserving, proved via Proposition 5.21
(`eq_martinFilterDeg_of_cones_mem_projective`). -/
theorem almostOrderPreserving_const_or_measurePreserving_projective
    (hPD : ProjectiveDeterminacy) {f : (ℕ → Bool) → (ℕ → Bool)}
    (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f) (haop : IsAlmostOrderPreserving f) :
    IsConstOnCone f ∨ IsMeasurePreserving f := by
  by_cases hconst : IsConstOnCone f
  · exact Or.inl hconst
  · right
    let V := pushforwardFilter (inducedDegFun f) martinFilterDeg
    have hF : ProjectiveDegFun (inducedDegFun f) := projectiveDegFun_inducedDegFun hf hinv
    have hV_uf : IsRelativeUltrafilter ProjectiveDegSets V :=
      isRelativeUltrafilter_pushforwardFilter
        (isRelativeUltrafilter_martinFilterDeg_projective hPD)
        (fun _ hB ↦ isProjectiveDegSet_preimage hF hB)
    have hV_cc : IsCountablyCompleteOn ProjectiveDegSets V :=
      isCountablyCompleteOn_pushforwardFilter
        (isCountablyCompleteOn_martinFilterDeg ProjectiveDegSets)
        (fun _ hB ↦ isProjectiveDegSet_preimage hF hB)
    have hV_np : ¬ IsPrincipalRelativeUltrafilter ProjectiveDegSets V := fun hprin ↦
      hconst ((isConstOnCone_iff_pushforward_isPrincipal_projective hinv).mpr hprin)
    have hA_mem : {d : TotalTuringDegree | degCone d ∈ V} ∈ V := by
      refine ⟨botDeg, fun e _ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := degT_surjective e
      obtain ⟨b, hb⟩ := haop x
      refine ⟨degT b, fun e' he' ↦ ?_⟩
      obtain ⟨y, rfl⟩ := degT_surjective e'
      rw [mem_preimage, inducedDegFun_degT hinv, inducedDegFun_degT hinv]
      exact hb y he'
    have hpres : ∀ B ∈ ProjectiveDegSets, B ∈ V ↔ B ∈ martinFilterDeg :=
      eq_martinFilterDeg_of_cones_mem_projective hPD hV_uf hV_cc hV_np
        (isProjectiveDegSet_cones_mem_pushforward hf hinv) hA_mem
    exact (isMeasurePreserving_iff_preserves_martinFilterDeg_projective hPD hinv).mpr hpres

/-- **Corollary 5.23** (`main.tex:1692–1701`): under `Descriptive.ProjectiveDeterminacy`, Part 1
of Martin's Conjecture holds for every projective Turing-invariant almost order-preserving function
`f : 2^ω → 2^ω`. -/
theorem part1_almostOrderPreserving_projective (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : IsProjectiveFun f) (hinv : IsTuringInvariant f)
    (haop : IsAlmostOrderPreserving f) :
    IsConstOnCone f ∨ IsAboveIdOnCone f :=
  (almostOrderPreserving_const_or_measurePreserving_projective hPD hf hinv haop).imp_right
    fun hmp ↦ part1_measurePreserving_projective hPD hf hinv hmp

/-- **Corollary 5.23 (Borel specialization)** (`main.tex:1692–1701`): under
`Descriptive.ProjectiveDeterminacy`, Part 1 of Martin's Conjecture holds for every Borel
Turing-invariant almost order-preserving function `f : 2^ω → 2^ω`. -/
theorem part1_almostOrderPreserving_borel (hPD : ProjectiveDeterminacy)
    {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) (hinv : IsTuringInvariant f)
    (haop : IsAlmostOrderPreserving f) :
    IsConstOnCone f ∨ IsAboveIdOnCone f :=
  part1_almostOrderPreserving_projective hPD (Measurable.isProjectiveFun hf) hinv haop

end Papers.arxiv_2305_19646
