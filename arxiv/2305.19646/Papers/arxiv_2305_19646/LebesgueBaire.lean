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

public import PaperLib.SetTheory.FineStructureDeterminacy.BanachMazur
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Probability.ProductMeasure
public import Mathlib.SetTheory.Cardinal.Aleph
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.Topology.Baire.KuratowskiUlam

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Lebesgue and Baire Filters, Zero-One Laws, and Constant-Ordinal Fibers

Formalization of Section 5.3 (`main.tex:1520–1617`, together with the Baire category analogue used
in `main.tex:1639–1641`) of Patrick Lutz and Benjamin Siskind, *Part 1 of Martin's Conjecture for
order-preserving and measure-preserving functions* (`arXiv:2305.19646`, JAMS 2024):
- The canonical fair-coin product (Lebesgue) probability measure `cantorMeasure` on Cantor space
  `ℕ → Bool` and tail-invariant subsets `IsTailInvariant`.
- **Theorem 5.14** (Kolmogorov's zero-one law) for both Lebesgue measure
  (`kolmogorov_zero_one_measure`) and Baire category (`kolmogorov_zero_one_baire`).
- **Theorem 5.15** (regularity properties from determinacy), proved under standard Lean axioms for
  projective sets under `Descriptive.ProjectiveDeterminacy`: the property of Baire via localized
  Banach–Mazur games (`baireMeasurableSet_of_projectiveDeterminacy`) and Lebesgue null-measurability
  via the Mycielski–Świerczkowski covering game (`coveringGamePayoff`,
  `nullMeasurableSet_of_forall_isDetermined_coveringGame`,
  `nullMeasurableSet_of_projectiveDeterminacy`).
- **Proposition 5.16**: the Lebesgue filter `lebesgueFilterDeg` ($U_L$) and Baire filter
  `baireFilterDeg` ($U_B$) are countably complete relative ultrafilters on `BorelDegSets`
  unconditionally and on `ProjectiveDegSets` under `Descriptive.ProjectiveDeterminacy`.
- **Lemma 5.17** and **Corollary 5.18**: every measurable / Baire-measurable map from Cantor space
  (or total Turing degrees) to $\omega_1$ is constant on a positive-measure / nonmeager fiber (via
  Fubini's theorem and the Kuratowski–Ulam theorem), and hence on a set in $U_L$ / $U_B$.

## Main declarations
* `Papers.arxiv_2305_19646.fairCoinMeasure`, `Papers.arxiv_2305_19646.cantorMeasure`,
  `Papers.arxiv_2305_19646.IsTailInvariant`,
  `Papers.arxiv_2305_19646.isTailInvariant_of_isTuringInvariantSet`.
* `Papers.arxiv_2305_19646.kolmogorov_zero_one_measure`,
  `Papers.arxiv_2305_19646.kolmogorov_zero_one_baire`.
* `Papers.arxiv_2305_19646.baireMeasurableSet_of_projectiveDeterminacy`,
  `Papers.arxiv_2305_19646.coveringGamePayoff`,
  `Papers.arxiv_2305_19646.isProjectiveSet_coveringGamePayoff`,
  `Papers.arxiv_2305_19646.nullMeasurableSet_of_forall_isDetermined_coveringGame`,
  `Papers.arxiv_2305_19646.nullMeasurableSet_of_projectiveDeterminacy`.
* `Papers.arxiv_2305_19646.IsRelativeUltrafilter`,
  `Papers.arxiv_2305_19646.IsCountablyCompleteOn`,
  `Papers.arxiv_2305_19646.lebesgueFilterDeg`, `Papers.arxiv_2305_19646.baireFilterDeg`,
  `Papers.arxiv_2305_19646.BorelDegSets`, `Papers.arxiv_2305_19646.ProjectiveDegSets`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_lebesgueFilterDeg_borel`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_baireFilterDeg_borel`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_lebesgueFilterDeg_projective`,
  `Papers.arxiv_2305_19646.isRelativeUltrafilter_baireFilterDeg_projective`.
* `Papers.arxiv_2305_19646.exists_pos_measure_fiber_of_to_omega1`,
  `Papers.arxiv_2305_19646.exists_not_isMeagre_fiber_of_to_omega1`,
  `Papers.arxiv_2305_19646.exists_mem_lebesgueFilterDeg_fiber_of_to_omega1`,
  `Papers.arxiv_2305_19646.exists_mem_baireFilterDeg_fiber_of_to_omega1`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 5.3 (L1528–1549): `fairCoinMeasure`, `cantorMeasure`, `lebesgueFilterDeg`,
    `baireFilterDeg`, `IsTailInvariant`, `isTailInvariant_of_isTuringInvariantSet`.
  - Theorem 5.14 (L1551–1557): `kolmogorov_zero_one_measure`, `kolmogorov_zero_one_baire`.
  - Theorem 5.15 (L1559–1561): `baireMeasurableSet_of_projectiveDeterminacy`,
    `nullMeasurableSet_of_forall_isDetermined_coveringGame`,
    `nullMeasurableSet_of_projectiveDeterminacy`.
  - Proposition 5.16 (L1563–1569): `IsRelativeUltrafilter`, `IsCountablyCompleteOn`,
    `isRelativeUltrafilter_lebesgueFilterDeg_borel`, `isRelativeUltrafilter_baireFilterDeg_borel`,
    `isRelativeUltrafilter_lebesgueFilterDeg_projective`,
    `isRelativeUltrafilter_baireFilterDeg_projective`.
  - Lemma 5.17 (`lemma:ultra_constantordinal`, L1575–1608, and Baire analogue L1639–1641):
    `exists_pos_measure_fiber_of_to_omega1`, `exists_not_isMeagre_fiber_of_to_omega1`.
  - Corollary 5.18 (L1610–1616): `exists_mem_lebesgueFilterDeg_fiber_of_to_omega1`,
    `exists_mem_baireFilterDeg_fiber_of_to_omega1`.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive Filter MeasureTheory PiNat ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal

/-! ### Canonical Lebesgue (fair coin) measure on Cantor space and tail invariance -/

/-- The fair-coin probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `fairCoinMeasure`. -/
theorem fairCoinMeasure_def :
    fairCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := rfl

/-- `fairCoinMeasure` assigns mass `1 / 2` to `{false}`. -/
theorem fairCoinMeasure_singleton_false :
    fairCoinMeasure ({false} : Set Bool) = 1 / 2 := by
  simp [fairCoinMeasure]

/-- `fairCoinMeasure` assigns mass `1 / 2` to `{true}`. -/
theorem fairCoinMeasure_singleton_true :
    fairCoinMeasure ({true} : Set Bool) = 1 / 2 := by
  simp [fairCoinMeasure]

/-- `fairCoinMeasure` assigns mass `1 / 2` to every singleton `{b}`. -/
@[simp] theorem fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = 1 / 2 := by
  cases b <;> simp [fairCoinMeasure]

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    rw [ENNReal.add_halves]

/-- The canonical Lebesgue (fair-coin product) probability measure $\lambda$ on Cantor space
`ℕ → Bool`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)

/-- Definitional unfolding of `cantorMeasure`. -/
theorem cantorMeasure_def :
    cantorMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure) := rfl

/-- `cantorMeasure` is a probability measure on Cantor space `ℕ → Bool`. -/
instance instIsProbabilityMeasureCantorMeasure : IsProbabilityMeasure cantorMeasure := by
  rw [cantorMeasure_def]; infer_instance

/-- A subset `A ⊆ 2^ω` is **tail-invariant** (closed under tail equivalence, `main.tex:1544`) if
modifying finitely many coordinates of `x` preserves membership in `A`. -/
def IsTailInvariant (A : Set (ℕ → Bool)) : Prop :=
  ∀ x y : ℕ → Bool, {n : ℕ | x n ≠ y n}.Finite → (x ∈ A ↔ y ∈ A)

/-- Definitional unfolding of `IsTailInvariant`. -/
theorem isTailInvariant_def (A : Set (ℕ → Bool)) :
    IsTailInvariant A = ∀ x y : ℕ → Bool, {n : ℕ | x n ≠ y n}.Finite → (x ∈ A ↔ y ∈ A) := rfl

/-- Flip all coordinates of `x : ℕ → Bool` lying in a finite set `F : Finset ℕ`. -/
private def flipFinset (F : Finset ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n ∈ F then !x n else x n

private lemma flipFinset_empty (x : ℕ → Bool) : flipFinset ∅ x = x := by
  funext n; simp [flipFinset]

private lemma flipFinset_insert {a : ℕ} {F : Finset ℕ} (ha : a ∉ F) (x : ℕ → Bool) :
    flipFinset (insert a F) x = flipAt a (flipFinset F x) := by
  funext n
  by_cases hna : n = a
  · subst hna; simp [flipFinset, ha]
  · simp [flipFinset, hna]

private lemma flipFinset_flipFinset (F G : Finset ℕ) (x : ℕ → Bool) :
    flipFinset F (flipFinset G x) = flipFinset (symmDiff F G) x := by
  funext n
  by_cases hF : n ∈ F <;> by_cases hG : n ∈ G <;>
    simp [flipFinset, Finset.mem_symmDiff, hF, hG]

private lemma flipFinset_involutive (F : Finset ℕ) : Function.Involutive (flipFinset F) := by
  intro x
  rw [flipFinset_flipFinset, symmDiff_self, Finset.bot_eq_empty, flipFinset_empty]

private lemma finite_diff_flipFinset (F : Finset ℕ) (x : ℕ → Bool) :
    {n : ℕ | x n ≠ flipFinset F x n}.Finite :=
  F.finite_toSet.subset fun n hn ↦ by
    by_contra hnot
    simp only [Finset.mem_coe] at hnot
    exact hn (by simp [flipFinset, hnot])

private lemma eq_flipFinset_of_finite_diff {x y : ℕ → Bool}
    (h : {n : ℕ | x n ≠ y n}.Finite) : y = flipFinset h.toFinset x := by
  funext n
  by_cases hxy : x n = y n
  · simp [flipFinset, hxy]
  · have hmem : n ∈ h.toFinset := h.mem_toFinset.mpr hxy
    simp only [flipFinset, hmem, ↓reduceIte]
    cases hx : x n <;> cases hy : y n <;> simp_all

private lemma continuous_flipFinset (F : Finset ℕ) : Continuous (flipFinset F) := by
  refine continuous_pi fun n ↦ ?_
  by_cases hn : n ∈ F
  · have h : (fun x : ℕ → Bool ↦ flipFinset F x n) = Bool.not ∘ fun x : ℕ → Bool ↦ x n := by
      funext x; simp [flipFinset, hn]
    rw [h]
    exact continuous_of_discreteTopology.comp (continuous_apply n)
  · simpa [flipFinset, hn] using continuous_apply n

private def flipFinsetHomeomorph (F : Finset ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := flipFinset F
  invFun := flipFinset F
  left_inv := flipFinset_involutive F
  right_inv := flipFinset_involutive F
  continuous_toFun := continuous_flipFinset F
  continuous_invFun := continuous_flipFinset F

private theorem turingLe_flipAt (m : ℕ) (x : ℕ → Bool) : turingLe (flipAt m x) x := by
  rw [turingLe_iff_computableIn]
  have hx : ComputableIn {cantorOracle x} x := turingLe_iff_computableIn.mp (turingLe_refl x)
  have hstep : Primrec (fun p : ℕ × Bool ↦ if p.1 = m then !p.2 else p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const m))
      (Primrec.not.comp Primrec.snd) Primrec.snd
  exact (hstep.to_comp.computableIn.comp (ComputableIn.id.pair hx)).of_eq fun n ↦ by
    by_cases h : n = m
    · subst h; simp
    · simp [h]

private theorem turingEquiv_flipAt (m : ℕ) (x : ℕ → Bool) : turingEquiv (flipAt m x) x :=
  turingEquiv_iff.mpr ⟨turingLe_flipAt m x, by
    simpa [flipAt_flipAt] using turingLe_flipAt m (flipAt m x)⟩

/-- Two reals differing at finitely many coordinates are Turing equivalent. -/
theorem turingEquiv_of_finite_diff {x y : ℕ → Bool} (h : {n : ℕ | x n ≠ y n}.Finite) :
    turingEquiv x y := by
  rw [eq_flipFinset_of_finite_diff h]
  classical
  induction h.toFinset using Finset.induction_on with
  | empty => rw [flipFinset_empty]
  | insert a F ha ih =>
    rw [flipFinset_insert ha]
    exact turingEquiv_trans ih (turingEquiv_symm (turingEquiv_flipAt a _))

/-- Every Turing-invariant subset of Cantor space is tail-invariant. -/
theorem isTailInvariant_of_isTuringInvariantSet {A : Set (ℕ → Bool)}
    (hA : IsTuringInvariantSet A) : IsTailInvariant A :=
  fun _ _ hfin ↦ hA (turingEquiv_of_finite_diff hfin)

/-- The preimage `degT ⁻¹' A` of any set of total Turing degrees is tail-invariant. -/
theorem isTailInvariant_preimage_degT (A : Set TotalTuringDegree) :
    IsTailInvariant (degT ⁻¹' A) :=
  isTailInvariant_of_isTuringInvariantSet fun _ _ hxy ↦ by
    rw [turingEquiv_def] at hxy
    simp [hxy]

/-! ### Theorem 5.14: Kolmogorov's zero-one law (measure and Baire category) -/

/-- **Theorem 5.14(1)** (`main.tex:1551–1554`, Kolmogorov's zero-one law for Lebesgue measure):
every tail-invariant Lebesgue (null-)measurable subset of Cantor space has measure `0` or `1`. -/
theorem kolmogorov_zero_one_measure {A : Set (ℕ → Bool)} (htail : IsTailInvariant A)
    (hmeas : NullMeasurableSet A cantorMeasure) :
    cantorMeasure A = 0 ∨ cantorMeasure A = 1 := by
  obtain ⟨B, hBA, hB_meas, hBA_ae⟩ := hmeas.exists_measurable_subset_ae_eq
  let B' : Set (ℕ → Bool) := ⋃ F : Finset ℕ, flipFinset F ⁻¹' B
  have hB'_meas : MeasurableSet B' :=
    MeasurableSet.iUnion fun F ↦ hB_meas.preimage (continuous_flipFinset F).measurable
  have hBB' : B ⊆ B' := fun x hx ↦
    mem_iUnion.mpr ⟨∅, by simpa [flipFinset_empty] using hx⟩
  have hB'A : B' ⊆ A := by
    intro x hx
    obtain ⟨F, hFx⟩ := mem_iUnion.mp hx
    exact (htail x (flipFinset F x) (finite_diff_flipFinset F x)).mpr (hBA hFx)
  have hmeas_eq : cantorMeasure B' = cantorMeasure A :=
    le_antisymm (measure_mono hB'A) ((measure_congr hBA_ae).symm.le.trans (measure_mono hBB'))
  have hB'_tail : IsTailInvariant B' := by
    intro x y hfin
    rw [eq_flipFinset_of_finite_diff hfin]
    constructor <;> intro hmem <;> obtain ⟨F, hF⟩ := mem_iUnion.mp hmem
    · refine mem_iUnion.mpr ⟨symmDiff F hfin.toFinset, ?_⟩
      simpa [mem_preimage, flipFinset_flipFinset, symmDiff_assoc, symmDiff_self,
        Finset.bot_eq_empty] using hF
    · refine mem_iUnion.mpr ⟨symmDiff F hfin.toFinset, ?_⟩
      simpa [mem_preimage, flipFinset_flipFinset] using hF
  let s : ℕ → MeasurableSpace (ℕ → Bool) :=
    fun n ↦ MeasurableSpace.comap (fun x : ℕ → Bool ↦ x n) inferInstance
  have h_le : ∀ n : ℕ, s n ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    fun n ↦ (measurable_pi_apply n).comap_le
  have h_indep : iIndep s cantorMeasure := by
    rw [cantorMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure) (X := fun _ (b : Bool) ↦ b)
      (fun _ ↦ measurable_id)
  have hB'_tail_meas : MeasurableSet[limsup s atTop] B' := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    let zeroPref : (ℕ → Bool) → (ℕ → Bool) := fun x n ↦ if n < N then false else x n
    have hpre : zeroPref ⁻¹' B' = B' := by
      ext x
      have hdiff : {n : ℕ | zeroPref x n ≠ x n}.Finite :=
        (Finset.range N).finite_toSet.subset fun n hn ↦ by
          by_contra hnot
          have hge : N ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hnot)
          exact hn (by simp [zeroPref, not_lt.mpr hge])
      exact hB'_tail (zeroPref x) x hdiff
    rw [← hpre]
    have hzp_meas : @Measurable (ℕ → Bool) (ℕ → Bool) (⨆ i ≥ N, s i) _ zeroPref := by
      refine Measurable.of_comap_le ?_
      change MeasurableSpace.comap zeroPref
        (⨆ k : ℕ, MeasurableSpace.comap (fun x : ℕ → Bool ↦ x k) inferInstance) ≤ ⨆ i ≥ N, s i
      rw [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro k
      rw [MeasurableSpace.comap_comp]
      by_cases hk : k < N
      · have hfun : ((fun x : ℕ → Bool ↦ x k) ∘ zeroPref) = fun _ ↦ false := by
          funext x; simp [zeroPref, hk]
        rw [hfun, MeasurableSpace.comap_const]
        exact bot_le
      · have hge : N ≤ k := not_lt.mp hk
        have hfun : ((fun x : ℕ → Bool ↦ x k) ∘ zeroPref) = fun x ↦ x k := by
          funext x; simp [zeroPref, hk]
        rw [hfun]
        exact le_iSup₂ (f := fun i (_ : i ≥ N) ↦ s i) k hge
    exact hzp_meas hB'_meas
  rw [← hmeas_eq]
  exact measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep hB'_tail_meas

/-- **Theorem 5.14(2)** (`main.tex:1551–1557`, Kolmogorov's zero-one law for Baire category):
every tail-invariant subset of Cantor space with the property of Baire is either meager or
comeager. -/
theorem kolmogorov_zero_one_baire {A : Set (ℕ → Bool)} (htail : IsTailInvariant A)
    (hbaire : BaireMeasurableSet A) :
    IsMeagre A ∨ A ∈ residual (ℕ → Bool) := by
  obtain ⟨U, hU_open, hAU⟩ := hbaire.residualEq_isOpen
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · left
    exact Filter.mem_of_superset hAU.mem_iff fun x hx hxA ↦ hx.1 hxA
  · right
    obtain ⟨m, hm⟩ := exists_wordCylinder_seqPrefix_subset hU_open hx₀
    let u : List Bool := seqPrefix x₀ m
    have hu_meagre : IsMeagre (wordCylinder u \ A) := by
      have hUA : IsMeagre (U \ A) :=
        Filter.mem_of_superset hAU.mem_iff fun x hx hxUA ↦ hxUA.2 (hx.2 hxUA.1)
      exact hUA.mono (sdiff_subset_sdiff_left hm)
    have hv_meagre : ∀ v : List Bool, v.length = m → IsMeagre (wordCylinder v \ A) := by
      intro v hv
      let F : Finset ℕ := (Finset.range m).filter (fun i ↦ u.getD i false ≠ v.getD i false)
      have hpre_cyl : flipFinset F ⁻¹' wordCylinder u = wordCylinder v := by
        ext y
        simp only [mem_preimage, mem_wordCylinder_iff, u, length_seqPrefix, hv]
        refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
        have him : i < m := hi
        have hiu : i < (seqPrefix x₀ m).length := by simpa using him
        have hu_get : (seqPrefix x₀ m).getD i false = (seqPrefix x₀ m)[i]'hiu := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu, Option.getD_some]
        have hv_get : v.getD i false = v[i]'(hv ▸ him) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hv ▸ him), Option.getD_some]
        by_cases hdiff : u.getD i false ≠ v.getD i false
        · have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr him, hdiff⟩
          simp only [flipFinset, hiF, ↓reduceIte]
          rw [hu_get, hv_get] at hdiff
          cases hy : y i <;> cases hx : (seqPrefix x₀ m)[i]'hiu <;>
            cases hvi : v[i]'(hv ▸ him) <;> simp_all
        · push Not at hdiff
          have hiF : i ∉ F := fun h ↦ (Finset.mem_filter.mp h).2 hdiff
          simp only [flipFinset, hiF, ↓reduceIte]
          rw [hu_get, hv_get] at hdiff
          rw [hdiff]
      have hpre_A : flipFinset F ⁻¹' A = A := by
        ext y
        exact htail (flipFinset F y) y
          ((finite_diff_flipFinset F y).subset fun n hn ↦ by simpa [ne_comm] using hn)
      have heq : wordCylinder v \ A = flipFinset F ⁻¹' (wordCylinder u \ A) := by
        rw [preimage_sdiff, hpre_cyl, hpre_A]
      rw [heq]
      exact hu_meagre.preimage_of_isOpenMap (flipFinsetHomeomorph F).continuous
        (flipFinsetHomeomorph F).isOpenMap
    have hcompl_eq : Aᶜ = ⋃ v ∈ {v : List Bool | v.length = m}, (wordCylinder v \ A) := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, Set.mem_sdiff, exists_prop]
      refine ⟨fun hx ↦ ⟨seqPrefix x m, length_seqPrefix x m,
        self_mem_wordCylinder_seqPrefix x m, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
    have hAc_meagre : IsMeagre Aᶜ := by
      rw [hcompl_eq]
      exact isMeagre_biUnion (Set.to_countable _) hv_meagre
    simpa [IsMeagre] using hAc_meagre

/-! ### Theorem 5.15: Baire property and Lebesgue measurability from determinacy -/

private theorem nonempty_equiv_nonemptyWord_nat : Nonempty (NonemptyWord Bool ≃ ℕ) := by
  have hinf : Infinite (NonemptyWord Bool) :=
    Infinite.of_injective
      (fun n : ℕ ↦ (⟨List.replicate (n + 1) false, by simp⟩ : NonemptyWord Bool))
      fun m n h ↦ by
        have hlen := congrArg (fun w : NonemptyWord Bool ↦ w.1.length) h
        simp only [List.length_replicate] at hlen
        omega
  let inst : Denumerable (NonemptyWord Bool) :=
    Denumerable.ofEncodableOfInfinite (NonemptyWord Bool)
  exact ⟨@Denumerable.eqv _ inst⟩

/-- **Theorem 5.15 (Baire property)** (`main.tex:1559–1561`): under `ProjectiveDeterminacy`, every
projective subset of Cantor space `ℕ → Bool` has the property of Baire. -/
theorem baireMeasurableSet_of_projectiveDeterminacy (hPD : ProjectiveDeterminacy)
    {A : Set (ℕ → Bool)} (hA : IsProjectiveSet A) : BaireMeasurableSet A := by
  obtain ⟨e⟩ := nonempty_equiv_nonemptyWord_nat
  refine baireMeasurableSet_of_forall_isDetermined_banachMazur fun u ↦ ?_
  have hX : IsProjectiveSet (banachMazurPayoff (shiftSet u A)) :=
    (hA.preimage (continuous_prependWord u)).preimage continuous_concatPlay
  have hlift_eq : liftPayoffInjective e (banachMazurPayoff (shiftSet u A)) =
      (fun y : ℕ → ℕ ↦ fun k ↦ e.symm (y k)) ⁻¹' banachMazurPayoff (shiftSet u A) := by
    ext y
    simp only [mem_liftPayoffInjective_iff, e.surjective.range_eq, mem_univ, not_true_eq_false,
      and_false, exists_false, false_or, mem_preimage]
    refine ⟨?_, fun hy ↦ ⟨fun k ↦ e.symm (y k), hy, funext fun k ↦ e.apply_symm_apply (y k)⟩⟩
    rintro ⟨x, hx, rfl⟩
    have hcomp : (fun k ↦ e.symm ((e ∘ x) k)) = x := funext fun k ↦ e.symm_apply_apply (x k)
    rwa [hcomp]
  have hcont : Continuous (fun y : ℕ → ℕ ↦ fun k ↦ e.symm (y k)) :=
    continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k)
  refine IsDetermined.of_liftPayoffInjective e.injective ?_
  rw [hlift_eq]
  exact hPD.isDetermined_of_isProjectiveSet (hX.preimage hcont)

/-- Decode a natural number move of Player II into a finite list of binary words. -/
def decodeCover (m : ℕ) : List (List Bool) :=
  (Encodable.decode (α := List (List Bool)) m).getD []

/-- Definitional unfolding of `decodeCover`. -/
theorem decodeCover_def (m : ℕ) :
    decodeCover m = (Encodable.decode (α := List (List Bool)) m).getD [] := rfl

private lemma decodeCover_encode (L : List (List Bool)) :
    decodeCover (Encodable.encode L) = L := by
  simp [decodeCover]

/-- The clopen subset of Cantor space covered by a finite list of binary words. -/
def coverSet (L : List (List Bool)) : Set (ℕ → Bool) :=
  ⋃ u ∈ L, wordCylinder u

/-- Definitional unfolding of `coverSet`. -/
theorem coverSet_def (L : List (List Bool)) :
    coverSet L = ⋃ u ∈ L, wordCylinder u := rfl

/-- The Cantor-space real played by Player I along the even coordinates of `p : ℕ → ℕ`. -/
def coveringPlayOne (p : ℕ → ℕ) : ℕ → Bool :=
  fun k ↦ decide (p (2 * k) = 1)

/-- Definitional unfolding of `coveringPlayOne`. -/
theorem coveringPlayOne_def (p : ℕ → ℕ) :
    coveringPlayOne p = fun k ↦ decide (p (2 * k) = 1) := rfl

/-- Legality condition for Player II's `k`-th move in the Mycielski–Świerczkowski covering game
with tolerance `ε`: `cantorMeasure (coverSet (decodeCover m)) ≤ ENNReal.ofReal ε * 4⁻¹ ^ (k + 1)`.
-/
def IsLegalCoverMove (ε : ℝ) (k m : ℕ) : Prop :=
  cantorMeasure (coverSet (decodeCover m)) ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 1)

/-- Definitional unfolding of `IsLegalCoverMove`. -/
theorem isLegalCoverMove_def (ε : ℝ) (k m : ℕ) :
    IsLegalCoverMove ε k m =
      (cantorMeasure (coverSet (decodeCover m)) ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 1)) :=
  rfl

/-- Payoff of the **Mycielski–Świerczkowski covering game** for `A ⊆ 2^ω` and `ε : ℝ`:
Player I plays binary digits `p (2 * k) < 2` assembling `x = coveringPlayOne p : ℕ → Bool`, while
Player II plays finite cylinder unions `decodeCover (p (2 * k + 1))` of measure at most
`ε / 4^(k + 1)`. Player I wins if Player I plays legally and either Player II violates a measure
bound or `x ∈ A` avoids all cylinders played by Player II. -/
def coveringGamePayoff (A : Set (ℕ → Bool)) (ε : ℝ) : Set (ℕ → ℕ) :=
  {p : ℕ → ℕ |
    (∀ k : ℕ, p (2 * k) < 2) ∧
    ((∃ k : ℕ, ¬ IsLegalCoverMove ε k (p (2 * k + 1))) ∨
      (coveringPlayOne p ∈ A ∧
        coveringPlayOne p ∉ ⋃ k : ℕ, coverSet (decodeCover (p (2 * k + 1)))))}

/-- Definitional unfolding of `coveringGamePayoff`. -/
theorem coveringGamePayoff_def (A : Set (ℕ → Bool)) (ε : ℝ) :
    coveringGamePayoff A ε =
      {p : ℕ → ℕ |
        (∀ k : ℕ, p (2 * k) < 2) ∧
        ((∃ k : ℕ, ¬ IsLegalCoverMove ε k (p (2 * k + 1))) ∨
          (coveringPlayOne p ∈ A ∧
            coveringPlayOne p ∉ ⋃ k : ℕ, coverSet (decodeCover (p (2 * k + 1)))))} := rfl

private lemma continuous_coveringPlayOne : Continuous coveringPlayOne :=
  continuous_pi fun k ↦
    (continuous_of_discreteTopology (f := fun a : ℕ ↦ decide (a = 1))).comp
      (continuous_apply (2 * k))

private lemma isOpen_coverSet (L : List (List Bool)) : IsOpen (coverSet L) :=
  isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder u

/-- The covering game payoff `coveringGamePayoff A ε` is projective whenever `A` is projective. -/
theorem isProjectiveSet_coveringGamePayoff {A : Set (ℕ → Bool)} (hA : IsProjectiveSet A)
    (ε : ℝ) : IsProjectiveSet (coveringGamePayoff A ε) := by
  obtain ⟨n, hn, hAn⟩ := hA
  refine ⟨n, hn, ?_⟩
  let C₁ : Set (ℕ → ℕ) := {p : ℕ → ℕ | ∀ k : ℕ, p (2 * k) < 2}
  let O₂ : Set (ℕ → ℕ) := {p : ℕ → ℕ | ∃ k : ℕ, ¬ IsLegalCoverMove ε k (p (2 * k + 1))}
  let C₃ : Set (ℕ → ℕ) :=
    {p : ℕ → ℕ | coveringPlayOne p ∉ ⋃ k : ℕ, coverSet (decodeCover (p (2 * k + 1)))}
  have hC₁_closed : IsClosed C₁ := by
    have hEq : C₁ = ⋂ k : ℕ, (fun p : ℕ → ℕ ↦ p (2 * k)) ⁻¹' {a : ℕ | a < 2} := by
      ext p; simp [C₁]
    rw [hEq]
    exact isClosed_iInter fun k ↦ (isClosed_discrete _).preimage (continuous_apply (2 * k))
  have hO₂_open : IsOpen O₂ := by
    have hEq : O₂ = ⋃ k : ℕ,
        (fun p : ℕ → ℕ ↦ p (2 * k + 1)) ⁻¹' {m : ℕ | ¬ IsLegalCoverMove ε k m} := by
      ext p; simp [O₂]
    rw [hEq]
    exact isOpen_iUnion fun k ↦ (isOpen_discrete _).preimage (continuous_apply (2 * k + 1))
  have hC₃_closed : IsClosed C₃ := by
    rw [← isOpen_compl_iff]
    have hEq : C₃ᶜ = ⋃ k : ℕ, ⋃ m : ℕ,
        ((fun p : ℕ → ℕ ↦ p (2 * k + 1)) ⁻¹' {m} ∩
          coveringPlayOne ⁻¹' coverSet (decodeCover m)) := by
      ext p
      simp only [C₃, mem_compl_iff, mem_ofPred_eq, not_not, mem_iUnion, mem_inter_iff,
        mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, p (2 * k + 1), rfl, hk⟩, fun ⟨k, m, hm, hcov⟩ ↦ ⟨k, hm ▸ hcov⟩⟩
    rw [hEq]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun m ↦
      ((isOpen_discrete _).preimage (continuous_apply (2 * k + 1))).inter
        ((isOpen_coverSet (decodeCover m)).preimage continuous_coveringPlayOne)
  have hEq : coveringGamePayoff A ε = C₁ ∩ (O₂ ∪ (coveringPlayOne ⁻¹' A ∩ C₃)) := by
    ext p; rfl
  rw [hEq]
  exact (hC₁_closed.isProjectiveSigma_one.mono hn).inter
    ((hO₂_open.isProjectiveSigma_one.mono hn).union
      ((hAn.preimage continuous_coveringPlayOne).inter (hC₃_closed.isProjectiveSigma_one.mono hn)))

private lemma exists_coverSeq_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U) {ε : ℝ}
    (hε : 0 < ε) (hU_le : cantorMeasure U ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹) :
    ∃ L : ℕ → List (List Bool),
      (∀ k, cantorMeasure (coverSet (L k)) ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 1)) ∧
      U ⊆ ⋃ k, coverSet (L k) := by
  classical
  let M : Set (List Bool) :=
    {w : List Bool | wordCylinder w ⊆ U ∧
      ∀ v : List Bool, v <+: w → v ≠ w → ¬ (wordCylinder v ⊆ U)}
  have hM_cover : U = ⋃ w ∈ M, wordCylinder w := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hw ↦ hw.1)
    have hex : ∃ n : ℕ, wordCylinder (seqPrefix x n) ⊆ U :=
      exists_wordCylinder_seqPrefix_subset hU hx
    let n₀ := Nat.find hex
    refine mem_biUnion ⟨Nat.find_spec hex, fun v hvp hne hvU ↦ ?_⟩
      (self_mem_wordCylinder_seqPrefix x n₀)
    have hlt : v.length < n₀ := by
      have hle : v.length ≤ (seqPrefix x n₀).length := hvp.length_le
      rw [length_seqPrefix] at hle
      exact lt_of_le_of_ne hle fun heq ↦ hne (hvp.eq_of_length (by simp [heq, n₀]))
    have hv_eq : v = seqPrefix x v.length := by
      have hx_v : x ∈ wordCylinder v :=
        hvp.wordCylinder_subset (self_mem_wordCylinder_seqPrefix x n₀)
      exact (mem_wordCylinder_iff_seqPrefix_eq.mp hx_v).symm
    exact Nat.find_min hex hlt (hv_eq ▸ hvU)
  have hM_disj : M.PairwiseDisjoint wordCylinder := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (wordCylinder w₁) (wordCylinder w₂)
    rw [disjoint_wordCylinder_iff]
    rintro (h12 | h21)
    · exact hw₂.2 w₁ h12 hne hw₁.1
    · exact hw₁.2 w₂ h21 hne.symm hw₂.1
  have hinfW : Infinite (List Bool) :=
    Infinite.of_injective (fun n : ℕ ↦ List.replicate n false) fun m n h ↦ by
      have hlen := congrArg List.length h
      simpa using hlen
  let eW : ℕ ≃ List Bool :=
    (@Denumerable.eqv (List Bool) (Denumerable.ofEncodableOfInfinite (List Bool))).symm
  let C : ℕ → Set (ℕ → Bool) := fun n ↦ if eW n ∈ M then wordCylinder (eW n) else ∅
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := by
    intro i j hij
    by_cases hi : eW i ∈ M <;> by_cases hj : eW j ∈ M
    · simpa [C, hi, hj] using hM_disj hi hj (fun heq ↦ hij (eW.injective heq))
    · simp [C, hj]
    · simp [C, hi]
    · simp [C, hi]
  have hC_union : ⋃ n : ℕ, C n = U := by
    rw [hM_cover]
    ext x
    simp only [mem_iUnion, C]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with hM
      · exact ⟨eW n, hM, hn⟩
      · exact hn.elim
    · rintro ⟨w, hw, hxw⟩
      refine ⟨eW.symm w, ?_⟩
      simpa [hw] using hxw
  let R : ℕ → Set (ℕ → Bool) := fun N ↦ ⋃ i ≥ N, C i
  have hR_anti : Antitone R := fun m n hmn ↦
    iUnion₂_subset fun i hi ↦ subset_iUnion₂_of_subset i (hmn.trans hi) Subset.rfl
  have hR_meas : ∀ N, NullMeasurableSet (R N) cantorMeasure := fun N ↦
    (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ by
      dsimp only [C]; split_ifs
      exacts [measurableSet_wordCylinder _, MeasurableSet.empty]).nullMeasurableSet
  have hR_inter : ⋂ N : ℕ, R N = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨i, hxi⟩ : ∃ i, x ∈ C i := by
      have hx0 := mem_iInter.mp hx 0
      simpa [R] using hx0
    have hxi1 := mem_iInter.mp hx (i + 1)
    simp only [R, mem_iUnion] at hxi1
    obtain ⟨j, hj, hxj⟩ := hxi1
    exact Set.disjoint_left.mp (hC_disj (by omega : i ≠ j)) hxi hxj
  have hR_tendsto : Tendsto (fun N ↦ cantorMeasure (R N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop hR_meas hR_anti ⟨0, measure_ne_top _ _⟩
    rw [hR_inter, measure_empty] at ht
    exact ht
  have hpos_bound : ∀ k : ℕ, (0 : ℝ≥0∞) < ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 2) := fun k ↦
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  have hstep : ∀ (k m : ℕ), ∃ n : ℕ, m < n ∧
      cantorMeasure (R n) ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 2) := by
    intro k m
    have hev : ∀ᶠ n in atTop, cantorMeasure (R n) < ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 2) :=
      hR_tendsto.eventually (Iio_mem_nhds (hpos_bound k))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
    exact ⟨max M₀ (m + 1), by omega, (hM₀ _ (le_max_left _ _)).le⟩
  let N : ℕ → ℕ := Nat.rec 0 fun k prev ↦ (hstep k prev).choose
  have hN_lt : ∀ k, N k < N (k + 1) := fun k ↦ (hstep k (N k)).choose_spec.1
  have hN_le : ∀ k, cantorMeasure (R (N (k + 1))) ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 2) :=
    fun k ↦ (hstep k (N k)).choose_spec.2
  have hN_ge : ∀ k, k ≤ N k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => have := hN_lt k; omega
  let L : ℕ → List (List Bool) := fun k ↦
    ((List.range (N (k + 1) - N k)).map fun j ↦ eW (N k + j)).filter (fun w ↦ decide (w ∈ M))
  refine ⟨L, fun k ↦ ?_, fun x hxU ↦ ?_⟩
  · have hsub : coverSet (L k) ⊆ R (N k) := by
      intro x hx
      simp only [coverSet, mem_iUnion] at hx
      obtain ⟨w, hwL, hxw⟩ := hx
      simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hwL
      obtain ⟨⟨j, _, rfl⟩, hM⟩ := hwL
      exact mem_iUnion₂.mpr ⟨N k + j, by omega, by simpa [C, hM] using hxw⟩
    calc cantorMeasure (coverSet (L k)) ≤ cantorMeasure (R (N k)) := measure_mono hsub
      _ ≤ ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
        cases k with
        | zero =>
          have hR0 : R (N 0) = U := by simpa [N, R] using hC_union
          simpa [hR0] using hU_le
        | succ k => exact hN_le k
  · rw [← hC_union] at hxU
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
    have hiM : eW i ∈ M ∧ x ∈ wordCylinder (eW i) := by
      dsimp only [C] at hxi; split_ifs at hxi with hM
      · exact ⟨hM, hxi⟩
      · exact hxi.elim
    have hex_k : ∃ k : ℕ, i < N (k + 1) := ⟨i, lt_of_le_of_lt (hN_ge i) (hN_lt i)⟩
    let k₀ := Nat.find hex_k
    have hk_lt : i < N (k₀ + 1) := Nat.find_spec hex_k
    have hk_ge : N k₀ ≤ i := by
      cases hk0 : k₀ with
      | zero => simp [N]
      | succ j =>
        exact not_lt.mp (Nat.find_min hex_k (by omega : j < k₀))
    refine mem_iUnion.mpr ⟨k₀, mem_iUnion₂.mpr ⟨eW i, ?_, hiM.2⟩⟩
    simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨i - N k₀, by omega, ?_⟩, hiM.1⟩
    congr 1; omega

private lemma ennreal_tsum_half_pow_succ : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) = 1 := by
  have hfac : (fun k : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = fun k ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
    funext k; rw [pow_succ']
  rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.add_halves 1]
    simp [one_div]
  rw [h1]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- **Mycielski–Świerczkowski Covering-Game Measurability Criterion**: if
`coveringGamePayoff (A \ B) ε` is determined for every Borel set `B` and every `ε > 0`, then `A` is
Lebesgue (null-)measurable with respect to `cantorMeasure`. -/
theorem nullMeasurableSet_of_forall_isDetermined_coveringGame {A : Set (ℕ → Bool)}
    (hdet : ∀ B : Set (ℕ → Bool), MeasurableSet B → ∀ ε : ℝ, 0 < ε →
      IsDetermined (coveringGamePayoff (A \ B) ε)) :
    NullMeasurableSet A cantorMeasure := by
  let S : Type := {B : Set (ℕ → Bool) // MeasurableSet B ∧ B ⊆ A}
  let s : ℝ≥0∞ := ⨆ B : S, cantorMeasure B.1
  have hs_ne_top : s ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun B ↦ prob_le_one)
  have hexB₀ : ∃ B₀ : Set (ℕ → Bool), MeasurableSet B₀ ∧ B₀ ⊆ A ∧ cantorMeasure B₀ = s := by
    rcases eq_or_ne s 0 with hs0 | hs0
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp [hs0]⟩
    · have hex_n (n : ℕ) : ∃ B : S, s - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < cantorMeasure B.1 := by
        rw [← lt_iSup_iff]
        exact ENNReal.sub_lt_self hs_ne_top hs0 (ENNReal.inv_ne_zero.mpr (by simp))
      choose Bn hBn using hex_n
      refine ⟨⋃ n, (Bn n).1, MeasurableSet.iUnion fun n ↦ (Bn n).2.1,
        iUnion_subset fun n ↦ (Bn n).2.2, ?_⟩
      refine le_antisymm (le_iSup (fun B : S ↦ cantorMeasure B.1)
        ⟨⋃ n, (Bn n).1, MeasurableSet.iUnion fun n ↦ (Bn n).2.1,
          iUnion_subset fun n ↦ (Bn n).2.2⟩) ?_
      have htend : Tendsto (fun n : ℕ ↦ cantorMeasure (⋃ k, (Bn k).1) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
          atTop (𝓝 (cantorMeasure (⋃ k, (Bn k).1) + 0)) :=
        tendsto_const_nhds.add
          (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      rw [add_zero] at htend
      refine ge_of_tendsto' htend fun n ↦ ?_
      calc s ≤ (s - ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := le_tsub_add
        _ ≤ cantorMeasure (Bn n).1 + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr; exact (hBn n).le
        _ ≤ cantorMeasure (⋃ k, (Bn k).1) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr; exact subset_iUnion (fun k ↦ (Bn k).1) n
  obtain ⟨B₀, hB₀_meas, hB₀_sub, hB₀_eq⟩ := hexB₀
  have hle_eps : ∀ ε : ℝ, 0 < ε → cantorMeasure (A \ B₀) ≤ ENNReal.ofReal ε := by
    intro ε hε
    rcases hdet B₀ hB₀_meas ε hε with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · exfalso
      let LegalTwo : Set (ℕ → ℕ) := {β : ℕ → ℕ | ∀ k : ℕ, IsLegalCoverMove ε k (β k)}
      have hLegalTwo_closed : IsClosed LegalTwo := by
        have hEq : LegalTwo = ⋂ k : ℕ,
            (fun β : ℕ → ℕ ↦ β k) ⁻¹' {m : ℕ | IsLegalCoverMove ε k m} := by
          ext β; simp [LegalTwo]
        rw [hEq]
        exact isClosed_iInter fun k ↦ (isClosed_discrete _).preimage (continuous_apply k)
      let g : (ℕ → ℕ) → (ℕ → Bool) := fun β ↦ coveringPlayOne (playAgainstOne σ β)
      have hg_cont : Continuous g := by
        refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun β ↦ ?_
        rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
        refine Filter.mem_of_superset
          ((isOpen_wordCylinder (seqPrefix β k)).mem_nhds (self_mem_wordCylinder_seqPrefix β k))
          fun β' hβ' ↦ ?_
        have hagr : ∀ i < k, β' i = β i := fun i hi ↦
          (mem_wordCylinder_iff.mp hβ' i (by simpa using hi)).trans (getElem_seqPrefix β k i _)
        change coveringPlayOne (playAgainstOne σ β') k = coveringPlayOne (playAgainstOne σ β) k
        simp only [coveringPlayOne, playAgainstOne_two_mul_congr σ hagr]
      let K : Set (ℕ → Bool) := g '' LegalTwo
      have hK_sub : K ⊆ A \ B₀ := by
        rintro _ ⟨β, hβ, rfl⟩
        have hwin := hσ (followsOne_playAgainstOne σ β)
        rcases hwin.2 with ⟨k, hk⟩ | ⟨hxA, _⟩
        · exact absurd (by simpa using hβ k) hk
        · exact hxA
      have hK_nm : NullMeasurableSet K cantorMeasure :=
        (hLegalTwo_closed.analyticSet.image_of_continuous hg_cont).nullMeasurableSet cantorMeasure
      have hK_pos : 0 < cantorMeasure K := by
        by_contra hnot
        have hK0 : cantorMeasure K = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
        have hε4 : ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ≠ 0 :=
          (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε).ne'
            (ENNReal.inv_ne_zero.mpr (by norm_num))).ne'
        obtain ⟨U, hKU, hU_open, hU_lt⟩ :=
          Set.exists_isOpen_lt_add (μ := cantorMeasure) K (measure_ne_top _ _) hε4
        rw [hK0, zero_add] at hU_lt
        obtain ⟨L, hL_le, hU_cov⟩ := exists_coverSeq_of_isOpen hU_open hε hU_lt.le
        let β : ℕ → ℕ := fun k ↦ Encodable.encode (L k)
        have hβ_leg : β ∈ LegalTwo := fun k ↦ by
          dsimp only [IsLegalCoverMove, β]
          simpa [decodeCover_encode] using hL_le k
        have hwin := hσ (followsOne_playAgainstOne σ β)
        rcases hwin.2 with ⟨k, hk⟩ | ⟨_, hnot_cov⟩
        · exact hk (by simpa using hβ_leg k)
        · have hxK : g β ∈ K := ⟨β, hβ_leg, rfl⟩
          have hx_cov :
              g β ∈ ⋃ k : ℕ, coverSet (decodeCover (playAgainstOne σ β (2 * k + 1))) := by
            simpa [decodeCover_encode, β] using hU_cov (hKU hxK)
          exact hnot_cov hx_cov
      obtain ⟨B₁, hB₁K, hB₁_meas, hB₁_ae⟩ := hK_nm.exists_measurable_subset_ae_eq
      have hB₁_pos : 0 < cantorMeasure B₁ := (measure_congr hB₁_ae).symm ▸ hK_pos
      have hB₁_sub : B₁ ⊆ A \ B₀ := hB₁K.trans hK_sub
      have hdisj : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun x hx0 hx1 ↦ (hB₁_sub hx1).2 hx0
      have hU_le : cantorMeasure (B₀ ∪ B₁) ≤ s :=
        le_iSup (fun B : S ↦ cantorMeasure B.1)
          ⟨B₀ ∪ B₁, hB₀_meas.union hB₁_meas, union_subset hB₀_sub (hB₁_sub.trans sdiff_subset)⟩
      rw [measure_union hdisj hB₁_meas, hB₀_eq] at hU_le
      exact not_lt_of_ge hU_le (ENNReal.lt_add_right hs_ne_top hB₁_pos.ne')
    · let extBits (k : ℕ) (v : Fin (k + 1) → Bool) : ℕ → ℕ :=
        fun j ↦ if h : j < k + 1 then Bool.toNat (v ⟨j, h⟩) else 0
      let mv (k : ℕ) (v : Fin (k + 1) → Bool) : ℕ :=
        playAgainstTwo τ (extBits k v) (2 * k + 1)
      have hmv_leg (k : ℕ) (v : Fin (k + 1) → Bool) : IsLegalCoverMove ε k (mv k v) := by
        by_contra hnot
        refine hτ (followsTwo_playAgainstTwo τ (extBits k v)) ⟨fun j ↦ ?_, Or.inl ⟨k, hnot⟩⟩
        rw [playAgainstTwo_two_mul]
        dsimp only [extBits]
        split_ifs with h
        · cases v ⟨j, h⟩ <;> simp
        · simp
      have hcov : A \ B₀ ⊆ ⋃ k : ℕ, ⋃ v : Fin (k + 1) → Bool, coverSet (decodeCover (mv k v)) := by
        intro x hx
        let ax : ℕ → ℕ := fun j ↦ Bool.toNat (x j)
        have hnot_win := hτ (followsTwo_playAgainstTwo τ ax)
        have hleg1 : ∀ j : ℕ, playAgainstTwo τ ax (2 * j) < 2 := fun j ↦ by
          rw [playAgainstTwo_two_mul]; dsimp only [ax]; cases x j <;> simp
        have hplay1 : coveringPlayOne (playAgainstTwo τ ax) = x := by
          funext j; simp only [coveringPlayOne, playAgainstTwo_two_mul, ax]
          cases x j <;> rfl
        have hmem_cov : x ∈ ⋃ k : ℕ, coverSet (decodeCover (playAgainstTwo τ ax (2 * k + 1))) := by
          by_contra hnot
          exact hnot_win ⟨hleg1, Or.inr ⟨hplay1.symm ▸ hx, hplay1.symm ▸ hnot⟩⟩
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem_cov
        let v : Fin (k + 1) → Bool := fun j ↦ x j.1
        have heq_mv : playAgainstTwo τ ax (2 * k + 1) = mv k v :=
          playAgainstTwo_two_mul_add_one_congr τ fun i hi ↦ by
            have hilt : i < k + 1 := Nat.lt_succ_of_le hi
            simp only [ax, extBits, v, hilt, ↓reduceDIte]
        exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨v, heq_mv ▸ hk⟩⟩
      calc cantorMeasure (A \ B₀)
          ≤ cantorMeasure (⋃ k : ℕ, ⋃ v : Fin (k + 1) → Bool, coverSet (decodeCover (mv k v))) :=
            measure_mono hcov
        _ ≤ ∑' k : ℕ, cantorMeasure (⋃ v : Fin (k + 1) → Bool, coverSet (decodeCover (mv k v))) :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ∑ v : Fin (k + 1) → Bool, cantorMeasure (coverSet (decodeCover (mv k v))) :=
            tsum_le_tsum fun k ↦ measure_iUnion_fintype_le _ _
        _ ≤ ∑' k : ℕ, ∑ _v : Fin (k + 1) → Bool, ENNReal.ofReal ε * (4 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
            tsum_le_tsum fun k ↦ Finset.sum_le_sum fun v _ ↦ hmv_leg k v
        _ = ∑' k : ℕ, ENNReal.ofReal ε * (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
            refine tsum_congr fun k ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have h24 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
              rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by simp))
                (Or.inl (by simp)), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
                one_mul]
            rw [mul_left_comm, ← mul_pow, h24]
        _ = ENNReal.ofReal ε := by
            rw [ENNReal.tsum_mul_left, ennreal_tsum_half_pow_succ, mul_one]
  have hzero : cantorMeasure (A \ B₀) = 0 := by
    by_contra hne
    have htop : cantorMeasure (A \ B₀) ≠ ∞ := measure_ne_top _ _
    have hpos : 0 < (cantorMeasure (A \ B₀)).toReal := ENNReal.toReal_pos hne htop
    have hle := hle_eps ((cantorMeasure (A \ B₀)).toReal / 2) (half_pos hpos)
    have hlt : ENNReal.ofReal ((cantorMeasure (A \ B₀)).toReal / 2) < cantorMeasure (A \ B₀) := by
      calc ENNReal.ofReal ((cantorMeasure (A \ B₀)).toReal / 2)
          < ENNReal.ofReal (cantorMeasure (A \ B₀)).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = cantorMeasure (A \ B₀) := ENNReal.ofReal_toReal htop
    exact not_lt_of_ge hle hlt
  have hae : B₀ =ᵐ[cantorMeasure] A := by
    rw [ae_eq_set]
    exact ⟨by simp [sdiff_eq_empty.mpr hB₀_sub], hzero⟩
  exact hB₀_meas.nullMeasurableSet.congr hae

/-- **Theorem 5.15 (Lebesgue measurability)** (`main.tex:1559–1561`): under
`ProjectiveDeterminacy`, every projective subset of Cantor space `ℕ → Bool` is Lebesgue
(null-)measurable with respect to `cantorMeasure`. -/
theorem nullMeasurableSet_of_projectiveDeterminacy (hPD : ProjectiveDeterminacy)
    {A : Set (ℕ → Bool)} (hA : IsProjectiveSet A) :
    NullMeasurableSet A cantorMeasure := by
  refine nullMeasurableSet_of_forall_isDetermined_coveringGame fun B hB ε _ ↦ ?_
  obtain ⟨n, hn, hAn⟩ := hA
  have hAB : IsProjectiveSet (A \ B) :=
    ⟨n, hn, hAn.inter ((hB.compl.isProjectiveDelta n).1)⟩
  exact hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_coveringGamePayoff hAB ε)

/-! ### Proposition 5.16: Lebesgue and Baire relative ultrafilters on the Turing degrees -/

/-- A family `F` of subsets of `TotalTuringDegree` is a **relative ultrafilter** on a collection
`ℬ` of sets of degrees if `F` is a proper filter on `ℬ` containing either `A` or `Aᶜ` for every
`A ∈ ℬ`. -/
def IsRelativeUltrafilter (ℬ : Set (Set TotalTuringDegree))
    (F : Set (Set TotalTuringDegree)) : Prop :=
  Set.univ ∈ F ∧
  ∅ ∉ F ∧
  (∀ ⦃A B : Set TotalTuringDegree⦄, A ∈ ℬ → B ∈ ℬ → A ∈ F → B ∈ F → A ∩ B ∈ F) ∧
  (∀ ⦃A B : Set TotalTuringDegree⦄, A ∈ ℬ → B ∈ ℬ → A ∈ F → A ⊆ B → B ∈ F) ∧
  (∀ A ∈ ℬ, A ∈ F ∨ Aᶜ ∈ F)

/-- Definitional unfolding of `IsRelativeUltrafilter`. -/
theorem isRelativeUltrafilter_def (ℬ F : Set (Set TotalTuringDegree)) :
    IsRelativeUltrafilter ℬ F =
      (Set.univ ∈ F ∧ ∅ ∉ F ∧
        (∀ ⦃A B : Set TotalTuringDegree⦄, A ∈ ℬ → B ∈ ℬ → A ∈ F → B ∈ F → A ∩ B ∈ F) ∧
        (∀ ⦃A B : Set TotalTuringDegree⦄, A ∈ ℬ → B ∈ ℬ → A ∈ F → A ⊆ B → B ∈ F) ∧
        (∀ A ∈ ℬ, A ∈ F ∨ Aᶜ ∈ F)) := rfl

/-- `F` is **countably complete on `ℬ`** if every countable intersection of sets in `ℬ ∩ F` belongs
to `F`. -/
def IsCountablyCompleteOn (ℬ : Set (Set TotalTuringDegree))
    (F : Set (Set TotalTuringDegree)) : Prop :=
  ∀ A : ℕ → Set TotalTuringDegree, (∀ n, A n ∈ ℬ ∧ A n ∈ F) → (⋂ n, A n) ∈ F

/-- Definitional unfolding of `IsCountablyCompleteOn`. -/
theorem isCountablyCompleteOn_def (ℬ F : Set (Set TotalTuringDegree)) :
    IsCountablyCompleteOn ℬ F =
      ∀ A : ℕ → Set TotalTuringDegree, (∀ n, A n ∈ ℬ ∧ A n ∈ F) → (⋂ n, A n) ∈ F := rfl

/-- The **Lebesgue filter** $U_L$ on total Turing degrees (`main.tex:1530–1534`):
$A \in U_L \iff \lambda(\{x \in 2^\omega \mid \mathrm{deg}_T(x) \in A\}) = 1$. -/
def lebesgueFilterDeg : Set (Set TotalTuringDegree) :=
  {A : Set TotalTuringDegree | cantorMeasure (degT ⁻¹' A) = 1}

/-- Definitional unfolding of `lebesgueFilterDeg`. -/
theorem lebesgueFilterDeg_def :
    lebesgueFilterDeg = {A : Set TotalTuringDegree | cantorMeasure (degT ⁻¹' A) = 1} := rfl

/-- The **Baire filter** $U_B$ on total Turing degrees (`main.tex:1535–1538`):
$A \in U_B \iff \{x \in 2^\omega \mid \mathrm{deg}_T(x) \in A\}$ is comeager in $2^\omega$. -/
def baireFilterDeg : Set (Set TotalTuringDegree) :=
  {A : Set TotalTuringDegree | degT ⁻¹' A ∈ residual (ℕ → Bool)}

/-- Definitional unfolding of `baireFilterDeg`. -/
theorem baireFilterDeg_def :
    baireFilterDeg = {A : Set TotalTuringDegree | degT ⁻¹' A ∈ residual (ℕ → Bool)} := rfl

/-- Borel sets of total Turing degrees (those whose pullback to `2^ω` is Borel). -/
def BorelDegSets : Set (Set TotalTuringDegree) :=
  {A : Set TotalTuringDegree | MeasurableSet (degT ⁻¹' A)}

/-- Definitional unfolding of `BorelDegSets`. -/
theorem borelDegSets_def :
    BorelDegSets = {A : Set TotalTuringDegree | MeasurableSet (degT ⁻¹' A)} := rfl

/-- Projective sets of total Turing degrees (those whose pullback to `2^ω` is projective). -/
def ProjectiveDegSets : Set (Set TotalTuringDegree) :=
  {A : Set TotalTuringDegree | IsProjectiveSet (degT ⁻¹' A)}

/-- Definitional unfolding of `ProjectiveDegSets`. -/
theorem projectiveDegSets_def :
    ProjectiveDegSets = {A : Set TotalTuringDegree | IsProjectiveSet (degT ⁻¹' A)} := rfl

private lemma isRelativeUltrafilter_lebesgueFilterDeg_of_nullMeasurable
    {ℬ : Set (Set TotalTuringDegree)}
    (hℬ : ∀ A ∈ ℬ, NullMeasurableSet (degT ⁻¹' A) cantorMeasure) :
    IsRelativeUltrafilter ℬ lebesgueFilterDeg := by
  refine ⟨by simp [lebesgueFilterDeg], by simp [lebesgueFilterDeg], ?_, ?_, ?_⟩
  · intro A B hA hB hAF hBF
    have hAc : cantorMeasure (degT ⁻¹' A)ᶜ = 0 := by
      rw [measure_compl₀ (hℬ A hA) (measure_ne_top _ _), measure_univ, hAF, tsub_self]
    have hBc : cantorMeasure (degT ⁻¹' B)ᶜ = 0 := by
      rw [measure_compl₀ (hℬ B hB) (measure_ne_top _ _), measure_univ, hBF, tsub_self]
    have hABc : cantorMeasure (degT ⁻¹' (A ∩ B))ᶜ = 0 := by
      rw [preimage_inter, compl_inter]
      exact measure_union_null hAc hBc
    have hAB_nm : NullMeasurableSet (degT ⁻¹' (A ∩ B)) cantorMeasure :=
      (hℬ A hA).inter (hℬ B hB)
    have hcompl := measure_compl₀ hAB_nm.compl (measure_ne_top _ _)
    rw [compl_compl, measure_univ, hABc, tsub_zero] at hcompl
    exact hcompl
  · intro A B _ _ hAF hAB
    exact le_antisymm prob_le_one (hAF ▸ measure_mono (preimage_mono hAB))
  · intro A hA
    rcases kolmogorov_zero_one_measure (isTailInvariant_preimage_degT A) (hℬ A hA) with h0 | h1
    · right
      change cantorMeasure (degT ⁻¹' Aᶜ) = 1
      rw [preimage_compl, measure_compl₀ (hℬ A hA) (measure_ne_top _ _), measure_univ, h0,
        tsub_zero]
    · left; exact h1

private lemma isCountablyCompleteOn_lebesgueFilterDeg_of_nullMeasurable
    {ℬ : Set (Set TotalTuringDegree)}
    (hℬ : ∀ A ∈ ℬ, NullMeasurableSet (degT ⁻¹' A) cantorMeasure) :
    IsCountablyCompleteOn ℬ lebesgueFilterDeg := by
  intro A hA
  have hAc : ∀ n, cantorMeasure (degT ⁻¹' A n)ᶜ = 0 := fun n ↦ by
    rw [measure_compl₀ (hℬ (A n) (hA n).1) (measure_ne_top _ _), measure_univ, (hA n).2, tsub_self]
  have hIc : cantorMeasure (degT ⁻¹' ⋂ n, A n)ᶜ = 0 := by
    rw [preimage_iInter, compl_iInter]
    exact measure_iUnion_null hAc
  have hI_nm : NullMeasurableSet (degT ⁻¹' ⋂ n, A n) cantorMeasure := by
    rw [preimage_iInter]
    exact NullMeasurableSet.iInter fun n ↦ hℬ (A n) (hA n).1
  have hcompl := measure_compl₀ hI_nm.compl (measure_ne_top _ _)
  rw [compl_compl, measure_univ, hIc, tsub_zero] at hcompl
  exact hcompl

private lemma isRelativeUltrafilter_baireFilterDeg_of_baireMeasurable
    {ℬ : Set (Set TotalTuringDegree)}
    (hℬ : ∀ A ∈ ℬ, BaireMeasurableSet (degT ⁻¹' A)) :
    IsRelativeUltrafilter ℬ baireFilterDeg := by
  refine ⟨by simp [baireFilterDeg], ?_, fun A B _ _ hA hB ↦ ?_,
    fun A _ _ _ hA hAB ↦ ?_, fun A hA ↦ ?_⟩
  · intro h
    exact not_nonempty_empty
      (dense_of_mem_residual (show (∅ : Set (ℕ → Bool)) ∈ residual (ℕ → Bool) from h)).nonempty
  · exact Filter.inter_mem (show degT ⁻¹' A ∈ residual (ℕ → Bool) from hA)
      (show degT ⁻¹' B ∈ residual (ℕ → Bool) from hB)
  · exact Filter.mem_of_superset (show degT ⁻¹' A ∈ residual (ℕ → Bool) from hA)
      (preimage_mono hAB)
  · rcases kolmogorov_zero_one_baire (isTailInvariant_preimage_degT A) (hℬ A hA) with hm | hr
    · right; exact hm
    · left; exact hr

private lemma isCountablyCompleteOn_baireFilterDeg (ℬ : Set (Set TotalTuringDegree)) :
    IsCountablyCompleteOn ℬ baireFilterDeg := fun A hA ↦ by
  change degT ⁻¹' ⋂ n, A n ∈ residual (ℕ → Bool)
  rw [preimage_iInter]
  exact countable_iInter_mem.mpr fun n ↦ (hA n).2

/-- **Proposition 5.16 (Lebesgue, Borel)** (`main.tex:1563–1569`): unconditionally under standard
Lean axioms, the Lebesgue filter `lebesgueFilterDeg` is a relative ultrafilter on `BorelDegSets`. -/
theorem isRelativeUltrafilter_lebesgueFilterDeg_borel :
    IsRelativeUltrafilter BorelDegSets lebesgueFilterDeg :=
  isRelativeUltrafilter_lebesgueFilterDeg_of_nullMeasurable fun _ (hA : MeasurableSet _) ↦
    hA.nullMeasurableSet

/-- Unconditionally under standard Lean axioms, `lebesgueFilterDeg` is countably complete on
`BorelDegSets`. -/
theorem isCountablyCompleteOn_lebesgueFilterDeg_borel :
    IsCountablyCompleteOn BorelDegSets lebesgueFilterDeg :=
  isCountablyCompleteOn_lebesgueFilterDeg_of_nullMeasurable fun _ (hA : MeasurableSet _) ↦
    hA.nullMeasurableSet

/-- **Proposition 5.16 (Baire, Borel)** (`main.tex:1563–1569`): unconditionally under standard Lean
axioms, the Baire filter `baireFilterDeg` is a relative ultrafilter on `BorelDegSets`. -/
theorem isRelativeUltrafilter_baireFilterDeg_borel :
    IsRelativeUltrafilter BorelDegSets baireFilterDeg :=
  isRelativeUltrafilter_baireFilterDeg_of_baireMeasurable fun _ (hA : MeasurableSet _) ↦
    hA.baireMeasurableSet

/-- Unconditionally under standard Lean axioms, `baireFilterDeg` is countably complete on
`BorelDegSets`. -/
theorem isCountablyCompleteOn_baireFilterDeg_borel :
    IsCountablyCompleteOn BorelDegSets baireFilterDeg :=
  isCountablyCompleteOn_baireFilterDeg BorelDegSets

/-- **Proposition 5.16 (Lebesgue, Projective)** (`main.tex:1563–1569`): under
`ProjectiveDeterminacy`, `lebesgueFilterDeg` is a relative ultrafilter on `ProjectiveDegSets`. -/
theorem isRelativeUltrafilter_lebesgueFilterDeg_projective (hPD : ProjectiveDeterminacy) :
    IsRelativeUltrafilter ProjectiveDegSets lebesgueFilterDeg :=
  isRelativeUltrafilter_lebesgueFilterDeg_of_nullMeasurable fun _ hA ↦
    nullMeasurableSet_of_projectiveDeterminacy hPD hA

/-- Under `ProjectiveDeterminacy`, `lebesgueFilterDeg` is countably complete on
`ProjectiveDegSets`. -/
theorem isCountablyCompleteOn_lebesgueFilterDeg_projective (hPD : ProjectiveDeterminacy) :
    IsCountablyCompleteOn ProjectiveDegSets lebesgueFilterDeg :=
  isCountablyCompleteOn_lebesgueFilterDeg_of_nullMeasurable fun _ hA ↦
    nullMeasurableSet_of_projectiveDeterminacy hPD hA

/-- **Proposition 5.16 (Baire, Projective)** (`main.tex:1563–1569`): under
`ProjectiveDeterminacy`, `baireFilterDeg` is a relative ultrafilter on `ProjectiveDegSets`. -/
theorem isRelativeUltrafilter_baireFilterDeg_projective (hPD : ProjectiveDeterminacy) :
    IsRelativeUltrafilter ProjectiveDegSets baireFilterDeg :=
  isRelativeUltrafilter_baireFilterDeg_of_baireMeasurable fun _ hA ↦
    baireMeasurableSet_of_projectiveDeterminacy hPD hA

/-- Unconditionally under standard Lean axioms, `baireFilterDeg` is countably complete on
`ProjectiveDegSets`. -/
theorem isCountablyCompleteOn_baireFilterDeg_projective :
    IsCountablyCompleteOn ProjectiveDegSets baireFilterDeg :=
  isCountablyCompleteOn_baireFilterDeg ProjectiveDegSets

/-! ### Lemma 5.17 & Corollary 5.18: Constant-ordinal fibers for measure and Baire category -/

private lemma countable_Iio_omega1 (β : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    (Set.Iio β).Countable := by
  have hcard : β.1.card ≤ Cardinal.aleph0 :=
    Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp β.2)
  have hIio_cnt : (Set.Iio β.1).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Ordinal.cardinalMk_Iio]
    simpa [Cardinal.lift_aleph0] using Cardinal.lift_le.{1}.mpr hcard
  exact hIio_cnt.preimage Subtype.val_injective

private lemma countable_Iic_omega1 (β : Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    (Set.Iic β).Countable := by
  have heq : Set.Iic β = insert β (Set.Iio β) := by
    ext α; simp [le_iff_eq_or_lt]
  rw [heq]
  exact (countable_Iio_omega1 β).insert β

/-- **Lemma 5.17 (Measure)** (`lemma:ultra_constantordinal`, `main.tex:1575–1608`): if the order
relation `{(x, y) | f x ≤ f y}` of `f : 2^ω → ω₁` is null-measurable for `λ × λ`, then some fiber
`f ⁻¹' {α}` has positive Lebesgue measure. -/
theorem exists_pos_measure_fiber_of_to_omega1
    {f : (ℕ → Bool) → Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    (hf_rel : NullMeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 ≤ f p.2}
      (cantorMeasure.prod cantorMeasure)) :
    ∃ α, 0 < cantorMeasure (f ⁻¹' {α}) := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ α, cantorMeasure (f ⁻¹' {α}) = 0 := fun α ↦ nonpos_iff_eq_zero.mp (hnot α)
  have hzero_cnt : ∀ S : Set (Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord),
      S.Countable → cantorMeasure (f ⁻¹' S) = 0 := fun S hS ↦ by
    have heq : f ⁻¹' S = ⋃ α ∈ S, f ⁻¹' {α} := by ext x; simp
    rw [heq]
    exact (measure_biUnion_null_iff hS).mpr fun α _ ↦ hzero α
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | f p.1 ≤ f p.2}
  obtain ⟨C, hCB, hC_meas, hCB_ae⟩ := hf_rel.exists_measurable_subset_ae_eq
  have hBC_null : (cantorMeasure.prod cantorMeasure) (B \ C) = 0 :=
    (ae_eq_set.mp hCB_ae).2
  have hsec_ae : ∀ᵐ x ∂cantorMeasure, cantorMeasure (Prod.mk x ⁻¹' C) = 1 := by
    filter_upwards [Measure.measure_ae_null_of_prod_null hBC_null] with x hx
    have hBx : cantorMeasure (Prod.mk x ⁻¹' B) = 1 := by
      have hcompl : (Prod.mk x ⁻¹' B)ᶜ = f ⁻¹' Set.Iio (f x) := by
        ext y; simp [B]
      have h0 : cantorMeasure (Prod.mk x ⁻¹' B)ᶜ = 0 := by
        rw [hcompl]; exact hzero_cnt _ (countable_Iio_omega1 (f x))
      have hcomp := measure_compl₀ (NullMeasurableSet.of_null h0) (measure_ne_top _ _)
      rw [compl_compl, measure_univ, h0, tsub_zero] at hcomp
      exact hcomp
    have hsub : Prod.mk x ⁻¹' B ⊆ (Prod.mk x ⁻¹' C) ∪ (Prod.mk x ⁻¹' (B \ C)) := by
      intro y hy
      by_cases hyC : (x, y) ∈ C
      · exact Or.inl hyC
      · exact Or.inr ⟨hy, hyC⟩
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = cantorMeasure (Prod.mk x ⁻¹' B) := hBx.symm
      _ ≤ cantorMeasure ((Prod.mk x ⁻¹' C) ∪ (Prod.mk x ⁻¹' (B \ C))) := measure_mono hsub
      _ ≤ cantorMeasure (Prod.mk x ⁻¹' C) + cantorMeasure (Prod.mk x ⁻¹' (B \ C)) :=
        measure_union_le _ _
      _ = cantorMeasure (Prod.mk x ⁻¹' C) := by
        rw [show cantorMeasure (Prod.mk x ⁻¹' (B \ C)) = 0 from hx, add_zero]
  have hC_one : (cantorMeasure.prod cantorMeasure) C = 1 := by
    rw [Measure.prod_apply hC_meas, lintegral_congr_ae hsec_ae, lintegral_const, measure_univ,
      mul_one]
  have hC_zero : (cantorMeasure.prod cantorMeasure) C = 0 := by
    rw [Measure.prod_apply_symm hC_meas]
    have hy0 : ∀ y : ℕ → Bool, cantorMeasure ((fun x ↦ (x, y)) ⁻¹' C) = 0 := fun y ↦ by
      refine nonpos_iff_eq_zero.mp ?_
      calc cantorMeasure ((fun x ↦ (x, y)) ⁻¹' C)
          ≤ cantorMeasure ((fun x ↦ (x, y)) ⁻¹' B) := measure_mono (preimage_mono hCB)
        _ = cantorMeasure (f ⁻¹' Set.Iic (f y)) := rfl
        _ = 0 := hzero_cnt _ (countable_Iic_omega1 (f y))
    simp [hy0]
  exact zero_ne_one (hC_zero.symm.trans hC_one)

/-- **Lemma 5.17 (Baire)** (`main.tex:1575–1608, 1639–1641`): if the order relation
`{(x, y) | f x ≤ f y}` of `f : 2^ω → ω₁` has the property of Baire in `2^ω × 2^ω`, then some fiber
`f ⁻¹' {α}` is nonmeager. -/
theorem exists_not_isMeagre_fiber_of_to_omega1
    {f : (ℕ → Bool) → Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    (hf_rel : BaireMeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 ≤ f p.2}) :
    ∃ α, ¬ IsMeagre (f ⁻¹' {α}) := by
  by_contra hnot
  push Not at hnot
  have hmeagre_cnt : ∀ S : Set (Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord),
      S.Countable → IsMeagre (f ⁻¹' S) := fun S hS ↦ by
    have heq : f ⁻¹' S = ⋃ α ∈ S, f ⁻¹' {α} := by ext x; simp
    rw [heq]
    exact isMeagre_biUnion hS fun α _ ↦ hnot α
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) := {p | f p.1 ≤ f p.2}
  have hB_meagre : IsMeagre B :=
    hf_rel.isMeagre_of_forall_isMeagre_curry_right fun y ↦
      hmeagre_cnt (Set.Iic (f y)) (countable_Iic_omega1 (f y))
  have hB_res : B ∈ residual ((ℕ → Bool) × (ℕ → Bool)) := by
    rw [← hf_rel.eventually_eventually_left_iff_mem_residual]
    refine Eventually.of_forall fun x ↦ ?_
    have hcompl : ((x, ·) ⁻¹' B)ᶜ = f ⁻¹' Set.Iio (f x) := by ext y; simp [B]
    have hm : IsMeagre ((x, ·) ⁻¹' B)ᶜ := hcompl ▸ hmeagre_cnt _ (countable_Iio_omega1 (f x))
    rw [IsMeagre, compl_compl] at hm
    exact hm
  exact not_isMeagre_of_mem_residual hB_res hB_meagre

/-- **Corollary 5.18 (Measure)** (`main.tex:1610–1616`): every function `F : D_T → ω₁` whose
pullback fibers and order relation are Lebesgue (null-)measurable is constant on a set in the
Lebesgue filter `lebesgueFilterDeg` ($U_L$). -/
theorem exists_mem_lebesgueFilterDeg_fiber_of_to_omega1
    {F : TotalTuringDegree → Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    (hF_fib : ∀ α, NullMeasurableSet ((F ∘ degT) ⁻¹' {α}) cantorMeasure)
    (hF_rel : NullMeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | F (degT p.1) ≤ F (degT p.2)}
      (cantorMeasure.prod cantorMeasure)) :
    ∃ α, F ⁻¹' {α} ∈ lebesgueFilterDeg := by
  obtain ⟨α, hα⟩ := exists_pos_measure_fiber_of_to_omega1 (f := F ∘ degT) hF_rel
  refine ⟨α, ?_⟩
  rcases kolmogorov_zero_one_measure (isTailInvariant_preimage_degT (F ⁻¹' {α})) (hF_fib α) with
    h0 | h1
  · exact absurd h0 hα.ne'
  · exact h1

/-- **Corollary 5.18 (Baire)** (`main.tex:1610–1616, 1639–1641`): every function `F : D_T → ω₁`
whose pullback fibers and order relation have the property of Baire is constant on a set in the
Baire filter `baireFilterDeg` ($U_B$). -/
theorem exists_mem_baireFilterDeg_fiber_of_to_omega1
    {F : TotalTuringDegree → Set.Iio (Cardinal.aleph 1 : Cardinal.{0}).ord}
    (hF_fib : ∀ α, BaireMeasurableSet ((F ∘ degT) ⁻¹' {α}))
    (hF_rel : BaireMeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | F (degT p.1) ≤ F (degT p.2)}) :
    ∃ α, F ⁻¹' {α} ∈ baireFilterDeg := by
  obtain ⟨α, hα⟩ := exists_not_isMeagre_fiber_of_to_omega1 (f := F ∘ degT) hF_rel
  refine ⟨α, ?_⟩
  rcases kolmogorov_zero_one_baire (isTailInvariant_preimage_degT (F ⁻¹' {α})) (hF_fib α) with
    hm | hr
  · exact absurd hm hα
  · exact hr

end Papers.arxiv_2305_19646
