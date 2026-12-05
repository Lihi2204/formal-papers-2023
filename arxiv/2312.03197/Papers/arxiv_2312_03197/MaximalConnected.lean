module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anika Njamcul, Aleksandar Pavlović, "On
   topology expansion using ideals", arXiv:2312.03197, https://arxiv.org/abs/2312.03197.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.MaximalConnected
public import Papers.arxiv_2312_03197.DenseSubmaximal

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Maximal Connected Spaces, Clark–Schneider Decomposition, and Real-Line Obstructions

This module formalizes Section 6 (*Remark on maximal connected spaces*) of Anika Njamcul and
Aleksandar Pavlović, *On topology expansion using ideals* (`arXiv:2312.03197`), using the
canonical `TopologicalSpace.IsMaximalConnected` and `TopologicalSpace.simpleExtension` carriers,
together with the `Fin 3` errata counterexample showing that nearly maximal connectedness does not
depend solely on regular open sets:

1. **Nearly maximal connectedness and Clark–Schneider decomposition (`IsNearlyMaximalConnected`,
   `isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace`)**: proves Theorem 1 of
   Clark and Schneider (`[CL]`): a space is maximal connected if and only if it is nearly maximal
   connected and submaximal.
2. **Forward preservation and `Fin 3` RO-equivalence counterexample
   (`isNearlyMaximalConnected_of_le_of_isROEquivalent`,
   `isMaximalConnected_idealTopology_denseFamilyIdeal_of_isNearlyMaximalConnected`,
   `exists_not_isNearlyMaximalConnected_and_isMaximalConnected_denseFamilyIdeal`)**: establishes the
   valid forward transfer when the base topology is nearly maximal connected, and proves on
   `Fin 3` with the indiscrete topology that the converse claim in `main.tex` L429–431 fails
   (an indiscrete three-point space is not nearly maximal connected, yet its $\tau^*(\mathcal{I}_D)$
   expansion for the principal dense family at `0` is RO-equivalent and maximal connected).
3. **Euclidean real-line obstruction (`not_isNearlyMaximalConnected_real`,
   `not_isMaximalConnected_idealTopology_denseFamilyIdeal_real`)**: proves via the Clark–Schneider
   test set that Euclidean $\mathbb{R}$ is not nearly maximal connected, and hence no expansion
   $\tau^*(\mathcal{I}_D)$ on Euclidean $\mathbb{R}$ is maximal connected.

All proofs are completely unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

Inside `namespace Papers.arxiv_2312_03197`:

- `IsNearlyMaximalConnected`,
  `isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace`:
  nearly maximal connectedness and the Clark–Schneider decomposition.
- `isNearlyMaximalConnected_of_le_of_isROEquivalent`,
  `isMaximalConnected_idealTopology_denseFamilyIdeal_of_isNearlyMaximalConnected`:
  forward transfer of nearly maximal connectedness and maximal connectedness along RO-equivalent
  refinements and maximal dense-family ideal expansions.
- `exists_not_isNearlyMaximalConnected_and_isMaximalConnected_denseFamilyIdeal`:
  `Fin 3` indiscrete counterexample showing that non-nearly-maximal-connected bases can still
  admit maximal connected RO-equivalent `idealTopology (denseFamilyIdeal D')` expansions.
- `not_isNearlyMaximalConnected_real`,
  `not_isMaximalConnected_idealTopology_denseFamilyIdeal_real`:
  Clark–Schneider obstruction showing no dense-family expansion on Euclidean $\mathbb{R}$ is
  maximal connected.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:2312.03197`), Section 6
  (`main.tex` L424–431):
  - Clark–Schneider Theorem 1 (`main.tex` L429): `IsNearlyMaximalConnected`,
    `isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace`.
  - Nearly maximal connected base transfer (`main.tex` L429, L431):
    `isNearlyMaximalConnected_of_le_of_isROEquivalent`,
    `isMaximalConnected_idealTopology_denseFamilyIdeal_of_isNearlyMaximalConnected`.
  - Real-line obstruction (`main.tex` L431): `not_isNearlyMaximalConnected_real`,
    `not_isMaximalConnected_idealTopology_denseFamilyIdeal_real`.

## Formalization Notes

- Section 6 (`main.tex` L429–431) claims that nearly maximal connectedness depends only on regular
  open sets and therefore fails for $\tau^*(\mathcal{I}_D)$ whenever $\tau$ is not nearly maximal
  connected. Counterexample on indiscrete `Fin 3`:
  `exists_not_isNearlyMaximalConnected_and_isMaximalConnected_denseFamilyIdeal`. The valid
  forward direction and the Euclidean $\mathbb{R}$ conclusion are proved directly. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_03197

open Filter Set TopologicalSpace Topology PaperLib.TopologicalSpace

section ClarkSchneiderAndTransfer

private theorem connectedSpace_of_isROEquivalent {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (hro : IsROEquivalent t₁ t₂) (hconn : @ConnectedSpace X t₂) :
    @ConnectedSpace X t₁ := by
  have hne : Nonempty X := @ConnectedSpace.toNonempty X t₂ hconn
  refine (@connectedSpace_iff_clopen X t₁).mpr ⟨hne, fun U hU ↦ ?_⟩
  have hU_ro₁ : @IsRegularOpen X t₁ U := @IsClopen.isRegularOpen X t₁ U hU
  have hUc_ro₁ : @IsRegularOpen X t₁ Uᶜ :=
    @IsClopen.isRegularOpen X t₁ Uᶜ (@IsClopen.compl X t₁ U hU)
  have hU_open₂ : @IsOpen X t₂ U :=
    @IsRegularOpen.isOpen X t₂ U ((isROEquivalent_iff.mp hro U).mp hU_ro₁)
  have hUc_open₂ : @IsOpen X t₂ Uᶜ :=
    @IsRegularOpen.isOpen X t₂ Uᶜ ((isROEquivalent_iff.mp hro Uᶜ).mp hUc_ro₁)
  have hU_clopen₂ : @IsClopen X t₂ U := ⟨(@isOpen_compl_iff X U t₂).mp hUc_open₂, hU_open₂⟩
  exact (@isClopen_iff X t₂ (@ConnectedSpace.toPreconnectedSpace X t₂ hconn) U).mp hU_clopen₂

/-- A topology $t$ on $X$ is **nearly maximal connected** if $(X, t)$ is connected and every
connected finer topology $t' \le t$ has the same semiregularization `deltaTopology` as $t$. -/
def IsNearlyMaximalConnected {X : Type*} (t : TopologicalSpace X) : Prop :=
  @ConnectedSpace X t ∧
    ∀ t' : TopologicalSpace X, t' ≤ t → @ConnectedSpace X t' →
      @deltaTopology X t' = @deltaTopology X t

/-- Explicit equational unfolding of `IsNearlyMaximalConnected`. -/
theorem isNearlyMaximalConnected_def {X : Type*} (t : TopologicalSpace X) :
    IsNearlyMaximalConnected t =
      (@ConnectedSpace X t ∧
        ∀ t' : TopologicalSpace X, t' ≤ t → @ConnectedSpace X t' →
          @deltaTopology X t' = @deltaTopology X t) := by
  rfl

/-- Logical equivalence unfolding `IsNearlyMaximalConnected`. -/
@[simp, grind =]
theorem isNearlyMaximalConnected_iff {X : Type*} {t : TopologicalSpace X} :
    IsNearlyMaximalConnected t ↔
      @ConnectedSpace X t ∧
        ∀ t' : TopologicalSpace X, t' ≤ t → @ConnectedSpace X t' →
          @deltaTopology X t' = @deltaTopology X t := by
  rfl

/-- **Clark–Schneider characterization**: a topology $t$ on $X$ is maximal connected if and only if
it is nearly maximal connected and submaximal. -/
theorem isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace
    {X : Type*} (t : TopologicalSpace X) :
    @IsMaximalConnected X t ↔ IsNearlyMaximalConnected t ∧ @IsSubmaximalSpace X t := by
  refine ⟨fun hmax ↦ ⟨isNearlyMaximalConnected_iff.mpr ⟨hmax.connectedSpace, ?_⟩, ?_⟩, ?_⟩
  · intro t' hle hc'
    have heq : t' = t := @IsMaximalConnected.eq_of_le X t hmax t' hle hc'
    rw [heq]
  · exact @IsMaximalConnected.isSubmaximalSpace X t hmax
  · rintro ⟨hnear, hsub⟩
    rcases isNearlyMaximalConnected_iff.mp hnear with ⟨hconn, hnear'⟩
    rw [@isMaximalConnected_iff X t]
    refine ⟨hconn, fun t' hlt hc' ↦ ?_⟩
    have hro : IsROEquivalent t t' :=
      isROEquivalent_iff_deltaTopology_eq.mpr (hnear' t' hlt.le hc').symm
    have heq : t' = t :=
      (isROMaximal_iff.mp ((isROMaximal_iff_isSubmaximalSpace t).mpr hsub)) t' hro hlt.le
    exact hlt.ne heq

/-- Forward transfer of nearly maximal connectedness: if `t` is nearly maximal connected and
`t' ≤ t` is an RO-equivalent refinement of `t`, then `t'` is also nearly maximal connected. -/
theorem isNearlyMaximalConnected_of_le_of_isROEquivalent {X : Type*} {t t' : TopologicalSpace X}
    (hnear : IsNearlyMaximalConnected t) (hle : t' ≤ t) (hro : IsROEquivalent t' t) :
    IsNearlyMaximalConnected t' := by
  rw [isNearlyMaximalConnected_iff]
  have hconn : @ConnectedSpace X t := (isNearlyMaximalConnected_iff.mp hnear).1
  refine ⟨connectedSpace_of_isROEquivalent hro hconn, fun s hs_le hs_conn ↦ ?_⟩
  have h1 : @deltaTopology X s = @deltaTopology X t :=
    (isNearlyMaximalConnected_iff.mp hnear).2 s (hs_le.trans hle) hs_conn
  have h2 : @deltaTopology X t' = @deltaTopology X t :=
    isROEquivalent_iff_deltaTopology_eq.mp hro
  exact h1.trans h2.symm

/-- If `(X, t)` is nearly maximal connected and `D'` is maximal with `HasDenseFiniteInter`, then
`idealTopology (denseFamilyIdeal D')` is maximal connected. -/
theorem isMaximalConnected_idealTopology_denseFamilyIdeal_of_isNearlyMaximalConnected
    {X : Type*} [t : TopologicalSpace X] {D' : Set (Set X)}
    (hnear : IsNearlyMaximalConnected t) (hmax : MaximalHasDenseFiniteInter D') :
    @IsMaximalConnected X (@idealTopology X t (denseFamilyIdeal D')) := by
  rw [isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace]
  refine ⟨isNearlyMaximalConnected_of_le_of_isROEquivalent hnear (idealTopology_le _)
    (isROEquivalent_idealTopology_denseFamilyIdeal hmax.hasDenseFiniteInter),
    isSubmaximalSpace_idealTopology_denseFamilyIdeal hmax⟩

end ClarkSchneiderAndTransfer

section SectionSixCounterexample

/-- **RO-equivalence counterexample for nearly maximal connectedness**: nearly maximal
connectedness does not depend solely on regular open sets, and starting from a
non-nearly-maximal-connected space need not prevent $\tau^*(\mathcal{I}_D)$ from being maximal
connected. On `Fin 3` with the indiscrete topology `⊤`, the maximal dense-FIP family
`D' = {D | 0 ∈ D}` produces `idealTopology (denseFamilyIdeal D') = particularPoint (Fin 3) 0`,
which is RO-equivalent to `⊤` and maximal connected (hence nearly maximal connected), whereas `⊤`
fails to be nearly maximal connected (witnessed by `excludedPoint (Fin 3) 1 ≤ ⊤`). -/
theorem exists_not_isNearlyMaximalConnected_and_isMaximalConnected_denseFamilyIdeal :
    ∃ (X : Type) (t : TopologicalSpace X) (D' : Set (Set X)),
      ¬ IsNearlyMaximalConnected t ∧
      MaximalHasDenseFiniteInter D' ∧
      IsROEquivalent (@idealTopology X t (denseFamilyIdeal D')) t ∧
      IsNearlyMaximalConnected (@idealTopology X t (denseFamilyIdeal D')) ∧
      @IsMaximalConnected X (@idealTopology X t (denseFamilyIdeal D')) := by
  let _ : TopologicalSpace (Fin 3) := ⊤
  let D' : Set (Set (Fin 3)) := {D : Set (Fin 3) | (0 : Fin 3) ∈ D}
  have hD'_prop : @HasDenseFiniteInter (Fin 3) ⊤ D' := by
    rw [@hasDenseFiniteInter_iff (Fin 3) ⊤]
    intro F hF
    have h0 : (0 : Fin 3) ∈ ⋂ D ∈ F, D := by
      simp only [mem_iInter]
      exact fun D hD ↦ hF D hD
    exact @dense_indiscrete (Fin 3) ⊤ inferInstance _ ⟨0, h0⟩
  have hmax : @MaximalHasDenseFiniteInter (Fin 3) ⊤ D' := by
    rw [@maximalHasDenseFiniteInter_iff (Fin 3) ⊤]
    refine ⟨hD'_prop, fun E hE hsub ↦ ?_⟩
    have h0E : ({(0 : Fin 3)} : Set (Fin 3)) ∈ E := hsub rfl
    exact fun D hDE ↦ by
      have hd : @Dense (Fin 3) ⊤ (D ∩ ({(0 : Fin 3)} : Set (Fin 3))) :=
        (@HasDenseFiniteInter.inter_mem_dense (Fin 3) ⊤ E hE D {0} hDE h0E)
      obtain ⟨x, hxD, hx0⟩ := hd.nonempty
      rw [mem_singleton_iff] at hx0
      subst hx0
      exact hxD
  have hmem_I : ∀ K : Set (Fin 3), K ∈ denseFamilyIdeal D' ↔ (0 : Fin 3) ∉ K := by
    intro K
    rw [mem_denseFamilyIdeal_iff]
    refine ⟨fun ⟨F, hFD, hKF⟩ h0K ↦ ?_, fun h0K ↦ ⟨{({(0 : Fin 3)} : Set (Fin 3))}, ?_, ?_⟩⟩
    · obtain ⟨D, hDF, h0Dc⟩ := mem_iUnion₂.mp (hKF h0K)
      exact h0Dc (hFD D hDF)
    · intro D hD
      rw [Finset.mem_singleton] at hD
      subst hD
      exact rfl
    · intro x hxK
      refine mem_iUnion₂.mpr ⟨{0}, Finset.mem_singleton_self _, fun hx0 ↦ ?_⟩
      rw [mem_singleton_iff] at hx0
      subst hx0
      exact h0K hxK
  have hI_eq : denseFamilyIdeal D' = Order.Ideal.principal ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := by
    ext K
    simp only [SetLike.mem_coe, hmem_I K, Order.Ideal.mem_principal]
    exact ⟨fun h0K x hxK h0x ↦ by rw [mem_singleton_iff] at h0x; subst h0x; exact h0K hxK,
      fun hsub h0K ↦ hsub h0K rfl⟩
  have htop_eq : @idealTopology (Fin 3) ⊤ (denseFamilyIdeal D') = particularPoint (Fin 3) 0 := by
    ext U
    have hcomp := isIdealCompatible_principal (⊤ : TopologicalSpace (Fin 3)) ({(0 : Fin 3)}ᶜ)
    change @IsOpen (Fin 3) (@idealTopology (Fin 3) ⊤ (denseFamilyIdeal D')) U ↔
      IsOpen[particularPoint (Fin 3) 0] U
    rw [hI_eq, hcomp.isOpen_idealTopology_iff_exists_sdiff, isOpen_particularPoint_iff]
    constructor
    · rintro ⟨V, K, hVo, hKI, rfl⟩
      rw [Order.Ideal.mem_principal] at hKI
      rcases (TopologicalSpace.isOpen_top_iff V).mp hVo with rfl | rfl
      · exact Or.inl (Set.empty_sdiff K)
      · exact Or.inr ⟨trivial, fun h0K ↦ hKI h0K rfl⟩
    · rintro (rfl | h0U)
      · exact ⟨∅, ∅, isOpen_empty, Order.Ideal.bot_mem _, by simp⟩
      · refine ⟨Set.univ, Uᶜ, isOpen_univ, Order.Ideal.mem_principal.mpr ?_, by simp⟩
        intro x hxU h0x
        rw [mem_singleton_iff] at h0x
        subst h0x
        exact hxU h0U
  have hmc : @IsMaximalConnected (Fin 3) (@idealTopology (Fin 3) ⊤ (denseFamilyIdeal D')) := by
    rw [htop_eq]
    exact isMaximalConnected_particularPoint 0
  have hnear_star :
      IsNearlyMaximalConnected (@idealTopology (Fin 3) ⊤ (denseFamilyIdeal D')) :=
    ((isMaximalConnected_iff_isNearlyMaximalConnected_and_isSubmaximalSpace _).mp hmc).1
  have hro : IsROEquivalent (@idealTopology (Fin 3) ⊤ (denseFamilyIdeal D'))
      (⊤ : TopologicalSpace (Fin 3)) :=
    @isROEquivalent_idealTopology_denseFamilyIdeal (Fin 3) ⊤ D' hmax.hasDenseFiniteInter
  have hnot_near : ¬ IsNearlyMaximalConnected (⊤ : TopologicalSpace (Fin 3)) := by
    intro hnear
    let t' : TopologicalSpace (Fin 3) := excludedPoint (Fin 3) 1
    have hc' : @ConnectedSpace (Fin 3) t' :=
      (isMaximalConnected_excludedPoint (1 : Fin 3)).connectedSpace
    have heq : @deltaTopology (Fin 3) t' = @deltaTopology (Fin 3) ⊤ :=
      (isNearlyMaximalConnected_iff.mp hnear).2 t' le_top hc'
    have hro' : IsROEquivalent t' (⊤ : TopologicalSpace (Fin 3)) :=
      isROEquivalent_iff_deltaTopology_eq.mpr heq
    have hcl0 : @closure (Fin 3) t' ({0} : Set (Fin 3)) = {0, 1} := by
      refine Subset.antisymm ?_ ?_
      · refine @closure_minimal (Fin 3) t' {0} {0, 1} ?_ ?_
        · exact Set.singleton_subset_iff.mpr (Or.inl rfl)
        · rw [isClosed_excludedPoint_iff]
          exact Or.inl (Or.inr rfl)
      · intro x hx
        rw [@mem_closure_iff (Fin 3) t']
        intro O hOo hxO
        rcases isOpen_excludedPoint_iff.mp hOo with h1nO | rfl
        · rcases hx with rfl | rfl
          · exact ⟨0, hxO, rfl⟩
          · exact False.elim (h1nO hxO)
        · exact ⟨0, Set.mem_univ 0, rfl⟩
    have hint01 : @interior (Fin 3) t' ({0, 1} : Set (Fin 3)) = {0} := by
      refine Subset.antisymm ?_ (@interior_maximal (Fin 3) t' {0, 1} {0}
        (Set.singleton_subset_iff.mpr (Or.inl rfl))
        (isOpen_excludedPoint_iff.mpr (Or.inl (by simp))))
      intro x hx
      have hx01 : x ∈ ({0, 1} : Set (Fin 3)) := @interior_subset (Fin 3) t' {0, 1} x hx
      rcases hx01 with rfl | rfl
      · exact rfl
      · have hopen_int : IsOpen[t'] (@interior (Fin 3) t' ({0, 1} : Set (Fin 3))) :=
          @isOpen_interior (Fin 3) t' _
        rcases isOpen_excludedPoint_iff.mp hopen_int with h1n | huniv
        · exact False.elim (h1n hx)
        · have h2_in : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
            @interior_subset (Fin 3) t' {0, 1} 2 (huniv ▸ Set.mem_univ 2)
          simp at h2_in
    have h0_ro_t' : @IsRegularOpen (Fin 3) t' {0} := by
      rw [@isRegularOpen_iff (Fin 3) t' {0}, hcl0, hint01]
    have h0_ro_top : @IsRegularOpen (Fin 3) ⊤ {0} := (isROEquivalent_iff.mp hro' {0}).mp h0_ro_t'
    have h0_open_top : IsOpen[(⊤ : TopologicalSpace (Fin 3))] {0} :=
      @IsRegularOpen.isOpen (Fin 3) ⊤ {0} h0_ro_top
    rcases (TopologicalSpace.isOpen_top_iff _).mp h0_open_top with hem | huniv
    · exact Set.singleton_ne_empty (0 : Fin 3) hem
    · have h1_in : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := huniv ▸ Set.mem_univ 1
      simp at h1_in
  exact ⟨Fin 3, ⊤, D', hnot_near, hmax, hro, hnear_star, hmc⟩

end SectionSixCounterexample

section RealLineObstruction

private abbrev eucReal : TopologicalSpace ℝ := PseudoMetricSpace.toUniformSpace.toTopologicalSpace

private noncomputable def oddHarmonicUnion : Set ℝ :=
  ⋃ n : ℕ, Set.Ioo (1 / (2 * (n : ℝ) + 2)) (1 / (2 * (n : ℝ) + 1))

private noncomputable def clarkSchneiderSet : Set ℝ := Set.Iic 0 ∪ oddHarmonicUnion

private lemma exists_oddHarmonic_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / (2 * (n : ℝ) + 1) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩; rw [div_lt_iff₀ (by positivity), mul_comm]; rw [div_lt_iff₀ hε] at hn; nlinarith

private lemma midpoint_mem_ball {x δ a b : ℝ} (ha : x - δ < a) (hb : b < x + δ) (hab : a ≤ b) :
    (a + b) / 2 ∈ Metric.ball x δ := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma notMem_clarkSchneiderSet_endpoint (n : ℕ) :
    (1 / (2 * (n : ℝ) + 1)) ∉ clarkSchneiderSet := by
  rintro (hle | hmem)
  · have hpos : (0 : ℝ) < 1 / (2 * (n : ℝ) + 1) := by positivity
    linarith [Set.mem_Iic.mp hle]
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · have hle : 2 * (m : ℝ) + 2 ≤ 2 * (n : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * m + 2 ≤ 2 * n + 1)
      linarith [hm.1, one_div_le_one_div_of_le (by positivity) hle]
    · exact lt_irrefl _ hm.2
    · have hlt : 2 * (n : ℝ) + 1 < 2 * (m : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * n + 1 < 2 * m + 1)
      linarith [hm.2, one_div_lt_one_div_of_lt (by positivity) hlt]

private lemma notMem_closure_clarkSchneiderSet_of_mem_gap (m : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo (1 / (2 * (m : ℝ) + 3)) (1 / (2 * (m : ℝ) + 2))) :
    z ∉ closure clarkSchneiderSet := by
  intro hcl
  obtain ⟨w, hwG, hw_cs⟩ := mem_closure_iff.mp hcl _ isOpen_Ioo hz
  rcases hw_cs with hw_le | hw_union
  · have hpos : (0 : ℝ) < 1 / (2 * (m : ℝ) + 3) := by positivity
    linarith [Set.mem_Iic.mp hw_le, hwG.1]
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hw_union
    rcases le_or_gt k m with hkm | hmk
    · have hle : 2 * (k : ℝ) + 2 ≤ 2 * (m : ℝ) + 2 := by
        exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * m + 2)
      linarith [hk.1, hwG.2, one_div_le_one_div_of_le (by positivity) hle]
    · have hle : 2 * (m : ℝ) + 3 ≤ 2 * (k : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * m + 3 ≤ 2 * k + 1)
      linarith [hk.2, hwG.1, one_div_le_one_div_of_le (by positivity) hle]

private lemma isOpen_oddHarmonicUnion : @IsOpen ℝ eucReal oddHarmonicUnion :=
  isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma not_isOpen_clarkSchneiderSet : ¬ IsOpen clarkSchneiderSet := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Or.inl (le_refl 0))
  obtain ⟨n, hlt_ε⟩ := exists_oddHarmonic_lt hε
  have hmem : (1 / (2 * (n : ℝ) + 1)) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact hlt_ε
  exact notMem_clarkSchneiderSet_endpoint n (hball hmem)

private lemma isRegularOpen_simpleExtension_clarkSchneiderSet :
    @IsRegularOpen ℝ (simpleExtension inferInstance clarkSchneiderSet) clarkSchneiderSet := by
  have hopen : IsOpen[simpleExtension inferInstance clarkSchneiderSet] clarkSchneiderSet :=
    isOpen_simpleExtension_self
  rw [@isRegularOpen_iff ℝ (simpleExtension inferInstance clarkSchneiderSet) clarkSchneiderSet]
  refine Subset.antisymm ?_
    (@IsOpen.subset_interior_closure ℝ (simpleExtension inferInstance clarkSchneiderSet)
      clarkSchneiderSet hopen)
  intro x hx_int; by_contra hx_not
  obtain ⟨U, V, hUo, _, hW_eq⟩ := isOpen_simpleExtension_iff.mp
    (@isOpen_interior ℝ (simpleExtension inferInstance clarkSchneiderSet)
      (@closure ℝ (simpleExtension inferInstance clarkSchneiderSet) clarkSchneiderSet))
  have hxU : x ∈ U := (hW_eq ▸ hx_int).resolve_right fun h ↦ hx_not h.2
  have hx_pos : 0 < x := lt_of_not_ge fun hle ↦ hx_not (Or.inl hle)
  have hU_cl_real : U ⊆ closure clarkSchneiderSet := by
    intro y hyU
    have hyW :
        y ∈ @interior ℝ (simpleExtension inferInstance clarkSchneiderSet)
          (@closure ℝ (simpleExtension inferInstance clarkSchneiderSet) clarkSchneiderSet) :=
      hW_eq ▸ Or.inl hyU
    have hy_cl := (@interior_subset ℝ (simpleExtension inferInstance clarkSchneiderSet) _) hyW
    rw [mem_closure_iff]; intro O hOo hyO
    exact (@mem_closure_iff ℝ (simpleExtension inferInstance clarkSchneiderSet)
      y clarkSchneiderSet).mp hy_cl O (hOo.simpleExtension) hyO
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (IsOpen.inter hUo isOpen_Ioi) x ⟨hxU, hx_pos⟩
  rcases le_or_gt (1 : ℝ) x with hge1 | hlt1
  · have hz_ball : x + δ / 2 ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
    obtain ⟨w, hw1, hw_cs⟩ := mem_closure_iff.mp (hU_cl_real (hball hz_ball).1)
      (Set.Ioi 1) isOpen_Ioi (Set.mem_Ioi.mpr (by linarith))
    rcases hw_cs with hw0 | hw_odd
    · linarith [Set.mem_Iic.mp hw0, Set.mem_Ioi.mp hw1]
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hw_odd
      have hle : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [hk.2, div_le_one_of_le₀ hle (by positivity), Set.mem_Ioi.mp hw1]
  · classical
    have hex : ∃ k : ℕ, 1 / (2 * (k : ℝ) + 3) < x := by
      obtain ⟨N, hN⟩ := exists_oddHarmonic_lt hx_pos
      refine ⟨N, lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hN⟩
    let k : ℕ := Nat.find hex
    have hk_gt : 1 / (2 * (k : ℝ) + 3) < x := Nat.find_spec hex
    have hk_le_odd : x ≤ 1 / (2 * (k : ℝ) + 1) := by
      cases hk0 : k with
      | zero => have h11 : (1 : ℝ) / (2 * ((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
                rw [h11]; exact le_of_lt hlt1
      | succ m =>
        have hnot_m : ¬ (1 / (2 * (m : ℝ) + 3) < x) := Nat.find_min hex (m := m) (by omega)
        push Not at hnot_m
        have hcast2 : 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) = 1 / (2 * (m : ℝ) + 3) := by push_cast; ring
        rwa [hcast2]
    rcases le_or_gt x (1 / (2 * (k : ℝ) + 2)) with hle_even | hgt_even
    · set a : ℝ := max (x - δ / 2) (1 / (2 * (k : ℝ) + 3))
      have ha_lt : a < x := max_lt (by linarith) hk_gt
      have hz_ball : (a + x) / 2 ∈ Metric.ball x δ :=
        midpoint_mem_ball (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (by linarith)
          (le_of_lt ha_lt)
      exact notMem_closure_clarkSchneiderSet_of_mem_gap k
        ⟨by linarith [le_max_right (x - δ / 2) (1 / (2 * (k : ℝ) + 3))], by linarith⟩
        (hU_cl_real (hball hz_ball).1)
    · have hxeq : x = 1 / (2 * (k : ℝ) + 1) :=
        le_antisymm hk_le_odd (le_of_not_gt fun hlt_odd ↦
          hx_not (Or.inr (mem_iUnion.mpr ⟨k, hgt_even, hlt_odd⟩)))
      cases hk0 : k with
      | zero => rw [hk0] at hxeq; norm_num at hxeq; linarith
      | succ m =>
        rw [hk0] at hxeq
        have hcast2 : 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) = 1 / (2 * (m : ℝ) + 3) := by push_cast; ring
        rw [hcast2] at hxeq
        have hm3_lt_m2 : 1 / (2 * (m : ℝ) + 3) < 1 / (2 * (m : ℝ) + 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        set b : ℝ := min (x + δ / 2) (1 / (2 * (m : ℝ) + 2))
        have hx_lt_b : x < b := lt_min (by linarith) (hxeq ▸ hm3_lt_m2)
        have hz_ball : (x + b) / 2 ∈ Metric.ball x δ :=
          midpoint_mem_ball (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
            (le_of_lt hx_lt_b)
        exact notMem_closure_clarkSchneiderSet_of_mem_gap m
          ⟨by linarith [hxeq], by linarith [min_le_right (x + δ / 2) (1 / (2 * (m : ℝ) + 2))]⟩
          (hU_cl_real (hball hz_ball).1)

private lemma isOpen_Iio_zero_real : @IsOpen ℝ eucReal (Set.Iio (0 : ℝ)) := isOpen_Iio
private lemma isOpen_Ioi_zero_real : @IsOpen ℝ eucReal (Set.Ioi (0 : ℝ)) := isOpen_Ioi
private lemma isPreconnected_Iio_zero_real : @IsPreconnected ℝ eucReal (Set.Iio (0 : ℝ)) :=
  isPreconnected_Iio
private lemma isPreconnected_Ioi_zero_real : @IsPreconnected ℝ eucReal (Set.Ioi (0 : ℝ)) :=
  isPreconnected_Ioi

private theorem isPreconnected_Iio_and_Ioi_of_ro_eq {t : TopologicalSpace ℝ}
    (hle : t ≤ eucReal) (hro : IsROEquivalent t eucReal) :
    @IsPreconnected ℝ t (Set.Iio 0) ∧ @IsPreconnected ℝ t (Set.Ioi 0) := by
  have hpre : ∀ S : Set ℝ, @IsOpen ℝ eucReal S → @IsPreconnected ℝ eucReal S →
      @IsPreconnected ℝ t S := by
    intro S hSo hSpre U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
    let V₁ : Set ℝ := S ∩ U₁; let V₂ : Set ℝ := S ∩ U₂
    have hV₁ : t.IsOpen V₁ := t.isOpen_inter S U₁ (hle S hSo) hU₁
    have hV₂ : t.IsOpen V₂ := t.isOpen_inter S U₂ (hle S hSo) hU₂
    let O₁ : Set ℝ := @interior ℝ t (@closure ℝ t V₁)
    let O₂ : Set ℝ := @interior ℝ t (@closure ℝ t V₂)
    have hO₁_ro : @IsRegularOpen ℝ eucReal O₁ :=
      (isROEquivalent_iff.mp hro O₁).mp (@isRegularOpen_interior_closure ℝ t V₁)
    have hO₂_ro : @IsRegularOpen ℝ eucReal O₂ :=
      (isROEquivalent_iff.mp hro O₂).mp (@isRegularOpen_interior_closure ℝ t V₂)
    have hcov' : S ⊆ O₁ ∪ O₂ := fun x hxS ↦ by
      rcases hcov hxS with hx1 | hx2
      · exact Or.inl ((@IsOpen.subset_interior_closure ℝ t V₁ hV₁) ⟨hxS, hx1⟩)
      · exact Or.inr ((@IsOpen.subset_interior_closure ℝ t V₂ hV₂) ⟨hxS, hx2⟩)
    obtain ⟨x₁, hxS₁, hx1⟩ := hne₁; obtain ⟨x₂, hxS₂, hx2⟩ := hne₂
    obtain ⟨x, _, hxO₁, hxO₂⟩ := hSpre O₁ O₂ (@IsRegularOpen.isOpen ℝ eucReal O₁ hO₁_ro)
      (@IsRegularOpen.isOpen ℝ eucReal O₂ hO₂_ro) hcov'
      ⟨x₁, hxS₁, (@IsOpen.subset_interior_closure ℝ t V₁ hV₁) ⟨hxS₁, hx1⟩⟩
      ⟨x₂, hxS₂, (@IsOpen.subset_interior_closure ℝ t V₂ hV₂) ⟨hxS₂, hx2⟩⟩
    obtain ⟨y, hyO₂, hyV₁⟩ := (@mem_closure_iff ℝ t x V₁).mp ((@interior_subset ℝ t _) hxO₁) O₂
      (@isOpen_interior ℝ t (@closure ℝ t V₂)) hxO₂
    obtain ⟨z, hzV₁, hzV₂⟩ := (@mem_closure_iff ℝ t y V₂).mp ((@interior_subset ℝ t _) hyO₂)
      V₁ hV₁ hyV₁
    have hz_mem : z ∈ S ∩ (U₁ ∩ U₂) := ⟨hzV₁.1, hzV₁.2, hzV₂.2⟩
    rw [hdisj] at hz_mem; exact hz_mem
  exact ⟨hpre (Set.Iio 0) isOpen_Iio_zero_real isPreconnected_Iio_zero_real,
    hpre (Set.Ioi 0) isOpen_Ioi_zero_real isPreconnected_Ioi_zero_real⟩

private theorem connectedSpace_simpleExtension_clarkSchneiderSet_of_ro_eq
    {t : TopologicalSpace ℝ} (hle : t ≤ eucReal) (hro : IsROEquivalent t eucReal)
    (hconn : @ConnectedSpace ℝ t) :
    @ConnectedSpace ℝ (simpleExtension t clarkSchneiderSet) := by
  obtain ⟨hIio_base, hIoi_base⟩ := isPreconnected_Iio_and_Ioi_of_ro_eq hle hro
  have hpre_exp : ∀ (S C : Set ℝ), @IsPreconnected ℝ t S → @IsOpen ℝ eucReal C →
      (∀ x ∈ S, x ∈ clarkSchneiderSet ↔ x ∈ C) →
      @IsPreconnected ℝ (simpleExtension t clarkSchneiderSet) S := by
    intro S C hS_pre hCo hSC W₁ W₂ hW₁ hW₂ hcov ⟨x₁, hx₁, hw₁⟩ ⟨x₂, hx₂, hw₂⟩
    rcases isOpen_simpleExtension_iff.mp hW₁ with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
    rcases isOpen_simpleExtension_iff.mp hW₂ with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
    obtain ⟨x, hxS, hx1, hx2⟩ := hS_pre (U₁ ∪ (V₁ ∩ C)) (U₂ ∪ (V₂ ∩ C))
      (@IsOpen.union ℝ _ _ t hU₁ (t.isOpen_inter V₁ C hV₁ (hle C hCo)))
      (@IsOpen.union ℝ _ _ t hU₂ (t.isOpen_inter V₂ C hV₂ (hle C hCo)))
      (fun x hx ↦ by
        rcases hcov hx with (h | ⟨h, hc⟩) | (h | ⟨h, hc⟩)
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr ⟨h, (hSC x hx).mp hc⟩),
          Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, (hSC x hx).mp hc⟩)])
      ⟨x₁, hx₁, by
        rcases hw₁ with h | ⟨h, hc⟩; exacts [Or.inl h, Or.inr ⟨h, (hSC x₁ hx₁).mp hc⟩]⟩
      ⟨x₂, hx₂, by
        rcases hw₂ with h | ⟨h, hc⟩; exacts [Or.inl h, Or.inr ⟨h, (hSC x₂ hx₂).mp hc⟩]⟩
    refine ⟨x, hxS, ?_, ?_⟩
    · rcases hx1 with h | ⟨h, hc⟩; exacts [Or.inl h, Or.inr ⟨h, (hSC x hxS).mpr hc⟩]
    · rcases hx2 with h | ⟨h, hc⟩; exacts [Or.inl h, Or.inr ⟨h, (hSC x hxS).mpr hc⟩]
  have hIio_pre := hpre_exp (Set.Iio 0) Set.univ hIio_base (@isOpen_univ ℝ eucReal)
    fun x hx ↦ ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (le_of_lt hx)⟩
  have hIoi_pre := hpre_exp (Set.Ioi 0) oddHarmonicUnion hIoi_base isOpen_oddHarmonicUnion
    fun x hx ↦ ⟨fun h ↦ h.resolve_left fun h0 ↦ not_lt_of_ge h0 hx, Or.inr⟩
  refine (@connectedSpace_iff_clopen ℝ (simpleExtension t clarkSchneiderSet)).mpr
    ⟨hconn.toNonempty, fun A hAcl ↦ ?_⟩
  have h_all_of_zero :
      ∀ B : Set ℝ, @IsClopen ℝ (simpleExtension t clarkSchneiderSet) B →
        (0 : ℝ) ∈ B → B = Set.univ := by
    intro B hBcl h0B
    have hB_open : IsOpen[simpleExtension t clarkSchneiderSet] B :=
      @IsClopen.isOpen ℝ (simpleExtension t clarkSchneiderSet) B hBcl
    have hB_closed : @IsClosed ℝ (simpleExtension t clarkSchneiderSet) B :=
      @IsClopen.isClosed ℝ (simpleExtension t clarkSchneiderSet) B hBcl
    rcases isOpen_simpleExtension_iff.mp hB_open with ⟨U, V, hUo, hVo, hB_eq⟩
    obtain ⟨G, hGo, h0G, hGB⟩ :
        ∃ G : Set ℝ, t.IsOpen G ∧ (0 : ℝ) ∈ G ∧ G ∩ clarkSchneiderSet ⊆ B := by
      rcases hB_eq ▸ h0B with h0U | ⟨h0V, _⟩
      · exact ⟨U, hUo, h0U, fun _ hy ↦ hB_eq ▸ Or.inl hy.1⟩
      · exact ⟨V, hVo, h0V, fun _ hy ↦ hB_eq ▸ Or.inr hy⟩
    have hG_ro : @IsRegularOpen ℝ eucReal (@interior ℝ t (@closure ℝ t G)) :=
      (isROEquivalent_iff.mp hro _).mp (@isRegularOpen_interior_closure ℝ t G)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (@IsRegularOpen.isOpen ℝ eucReal _ hG_ro) 0
      ((@IsOpen.subset_interior_closure ℝ t G hGo) h0G)
    have hG_dense_ball : ∀ y ∈ Metric.ball (0 : ℝ) ε, ∀ r > 0, (Metric.ball y r ∩ G).Nonempty :=
      fun y hy r hr ↦ (@mem_closure_iff ℝ t y G).mp ((@interior_subset ℝ t _) (hball hy))
        (Metric.ball y r) (hle _ Metric.isOpen_ball) (Metric.mem_ball_self hr)
    obtain ⟨wneg, hwneg_ball, hwneg_G⟩ := hG_dense_ball (-ε / 2) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
      linarith) (ε / 4) (by linarith)
    have hwneg_lt : wneg < 0 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hwneg_ball; linarith
    obtain ⟨n, h1_lt⟩ := exists_oddHarmonic_lt hε
    let aₙ : ℝ := 1 / (2 * (n : ℝ) + 2); let bₙ : ℝ := 1 / (2 * (n : ℝ) + 1)
    have ha_lt_b : aₙ < bₙ := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    set z : ℝ := (aₙ + bₙ) / 2 with hz_def
    have hz_pos : 0 < z := by positivity
    have hz_ball : z ∈ Metric.ball (0 : ℝ) ε :=
      midpoint_mem_ball (by linarith) (by linarith) (le_of_lt ha_lt_b)
    let r : ℝ := min ((bₙ - aₙ) / 2) (ε - z)
    have hr_pos : 0 < r := lt_min (by linarith) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz_ball; linarith)
    obtain ⟨wpos, hwpos_ball, hwpos_G⟩ := hG_dense_ball z hz_ball r hr_pos
    have hwpos_dist : |wpos - z| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hwpos_ball
    have hwpos_gt_a : aₙ < wpos := by
      have h1 : -(bₙ - aₙ) / 2 ≤ -r := by linarith [min_le_left ((bₙ - aₙ) / 2) (ε - z)]
      linarith [(abs_lt.mp hwpos_dist).1, hz_def]
    have hwpos_lt_b : wpos < bₙ := by
      have h1 : r ≤ (bₙ - aₙ) / 2 := min_le_left _ _
      linarith [(abs_lt.mp hwpos_dist).2, hz_def]
    have hBc_open : IsOpen[simpleExtension t clarkSchneiderSet] Bᶜ :=
      (@isOpen_compl_iff ℝ B (simpleExtension t clarkSchneiderSet)).mpr hB_closed
    refine eq_univ_of_univ_subset fun x _ ↦ ?_
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · by_contra hxB
      obtain ⟨w, _, hwB, hwBc⟩ := hIio_pre B Bᶜ
        (@IsClopen.isOpen ℝ (simpleExtension t clarkSchneiderSet) B hBcl) hBc_open
        (fun y _ ↦ by by_cases hy : y ∈ B <;> simp)
        ⟨wneg, hwneg_lt, hGB ⟨hwneg_G, Or.inl (le_of_lt hwneg_lt)⟩⟩ ⟨x, hlt, hxB⟩
      exact hwBc hwB
    · exact h0B
    · by_contra hxB
      obtain ⟨w, _, hwB, hwBc⟩ := hIoi_pre B Bᶜ
        (@IsClopen.isOpen ℝ (simpleExtension t clarkSchneiderSet) B hBcl) hBc_open
        (fun y _ ↦ by by_cases hy : y ∈ B <;> simp)
        ⟨wpos, lt_trans (by positivity) hwpos_gt_a,
          hGB ⟨hwpos_G, Or.inr (mem_iUnion.mpr ⟨n, hwpos_gt_a, hwpos_lt_b⟩)⟩⟩ ⟨x, hgt, hxB⟩
      exact hwBc hwB
  by_cases h0A : (0 : ℝ) ∈ A
  · exact Or.inr (h_all_of_zero A hAcl h0A)
  · exact Or.inl (compl_univ_iff.mp
      (h_all_of_zero Aᶜ (@IsClopen.compl ℝ (simpleExtension t clarkSchneiderSet) A hAcl) h0A))

/-- Euclidean $\mathbb{R}$ is not nearly maximal connected. -/
theorem not_isNearlyMaximalConnected_real :
    ¬ IsNearlyMaximalConnected (inferInstance : TopologicalSpace ℝ) := by
  intro hnear
  have hconn_real : ConnectedSpace ℝ :=
    connectedSpace_iff_univ.mpr
      ⟨Set.univ_nonempty, by
        rw [← Set.Iic_union_Ici (a := (0 : ℝ))]
        exact isPreconnected_Iic.union (0 : ℝ) (Set.mem_Iic.mpr le_rfl) (Set.mem_Ici.mpr le_rfl)
          isPreconnected_Ici⟩
  have hle : simpleExtension inferInstance clarkSchneiderSet ≤
      (inferInstance : TopologicalSpace ℝ) := simpleExtension_le
  have heq := (isNearlyMaximalConnected_iff.mp hnear).2 _ hle
    (connectedSpace_simpleExtension_clarkSchneiderSet_of_ro_eq
      le_rfl (IsROEquivalent.refl _) hconn_real)
  have hopen_delta_t' :
      @IsOpen ℝ (@deltaTopology ℝ (simpleExtension inferInstance clarkSchneiderSet))
        clarkSchneiderSet :=
    (@isOpen_deltaTopology_iff ℝ (simpleExtension inferInstance clarkSchneiderSet)).mpr
      (@IsRegularOpen.isDeltaOpen ℝ (simpleExtension inferInstance clarkSchneiderSet)
        clarkSchneiderSet isRegularOpen_simpleExtension_clarkSchneiderSet)
  rw [heq] at hopen_delta_t'
  exact not_isOpen_clarkSchneiderSet (le_deltaTopology _ hopen_delta_t')

/-- On Euclidean $\mathbb{R}$, for every family $\mathcal{D}'$ with `HasDenseFiniteInter`,
$\tau^*(\mathcal{I}_D)$ is not maximal connected. -/
theorem not_isMaximalConnected_idealTopology_denseFamilyIdeal_real
    {D' : Set (Set ℝ)} (hD' : HasDenseFiniteInter D') :
    ¬ @IsMaximalConnected ℝ (idealTopology (denseFamilyIdeal D')) := by
  intro hmax
  have hle : idealTopology (denseFamilyIdeal D') ≤ eucReal := idealTopology_le _
  have hro : IsROEquivalent (idealTopology (denseFamilyIdeal D')) eucReal :=
    isROEquivalent_idealTopology_denseFamilyIdeal hD'
  have hconn_exp : @ConnectedSpace ℝ
      (simpleExtension (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet) :=
    connectedSpace_simpleExtension_clarkSchneiderSet_of_ro_eq hle hro
      (@IsMaximalConnected.connectedSpace ℝ (idealTopology (denseFamilyIdeal D')) hmax)
  have heq_exp :
      simpleExtension (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet =
        idealTopology (denseFamilyIdeal D') :=
    @IsMaximalConnected.eq_of_le ℝ (idealTopology (denseFamilyIdeal D')) hmax _
      (@simpleExtension_le ℝ (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet) hconn_exp
  have hopen_cs : @IsOpen ℝ (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet := by
    rw [← heq_exp]
    exact isOpen_simpleExtension_self
  have hW_ro_real : @IsRegularOpen ℝ eucReal
      (@interior ℝ (idealTopology (denseFamilyIdeal D'))
        (@closure ℝ (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet)) :=
    (isROEquivalent_iff.mp hro _).mp
      (@isRegularOpen_interior_closure ℝ (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_ro_real.isOpen 0
    ((@IsOpen.subset_interior_closure ℝ (idealTopology (denseFamilyIdeal D'))
      clarkSchneiderSet hopen_cs) (Or.inl (le_refl 0)))
  have hcl_sub :
      @closure ℝ (idealTopology (denseFamilyIdeal D')) clarkSchneiderSet ⊆
        closure clarkSchneiderSet := by
    have hsplit : clarkSchneiderSet = ({0} : Set ℝ) ∪ (Set.Iio 0 ∪ oddHarmonicUnion) := by
      ext x; simp only [clarkSchneiderSet, mem_union, mem_Iic, mem_singleton_iff, mem_Iio]
      constructor
      · rintro (hle0 | hodd)
        · rcases lt_or_eq_of_le hle0 with hlt | rfl; exacts [Or.inr (Or.inl hlt), Or.inl rfl]
        · exact Or.inr (Or.inr hodd)
      · rintro (rfl | hlt | hodd); exacts [Or.inl (le_refl 0), Or.inl (le_of_lt hlt), Or.inr hodd]
    rw [hsplit, @closure_union ℝ (idealTopology (denseFamilyIdeal D'))]
    have h0_closed : @IsClosed ℝ (idealTopology (denseFamilyIdeal D')) ({0} : Set ℝ) :=
      (@isOpen_compl_iff ℝ ({0} : Set ℝ) (idealTopology (denseFamilyIdeal D'))).mp
        (hle _ isClosed_singleton.isOpen_compl)
    rw [@IsClosed.closure_eq ℝ (idealTopology (denseFamilyIdeal D')) ({0} : Set ℝ) h0_closed,
      (isCodenseIdeal_denseFamilyIdeal hD').closure_idealTopology_eq_of_isOpen
        (isOpen_Iio.union isOpen_oddHarmonicUnion)]
    exact union_subset (singleton_subset_iff.mpr (subset_closure (Or.inl (Set.mem_singleton 0))))
      (closure_mono fun _ hy ↦ Or.inr hy)
  obtain ⟨m, hm_odd⟩ := exists_oddHarmonic_lt hε
  have hm_lt : 1 / (2 * (m : ℝ) + 2) < ε :=
    lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hm_odd
  have hm3_lt_m2 : 1 / (2 * (m : ℝ) + 3) < 1 / (2 * (m : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpos_m3 : (0 : ℝ) < 1 / (2 * (m : ℝ) + 3) := by positivity
  set z : ℝ := (1 / (2 * (m : ℝ) + 3) + 1 / (2 * (m : ℝ) + 2)) / 2 with hz_def
  have hz_ball : z ∈ Metric.ball (0 : ℝ) ε :=
    midpoint_mem_ball (by linarith) (by linarith) (le_of_lt hm3_lt_m2)
  exact notMem_closure_clarkSchneiderSet_of_mem_gap m
    ⟨by linarith [hz_def], by linarith [hz_def]⟩
    (hcl_sub ((@interior_subset ℝ (idealTopology (denseFamilyIdeal D')) _) (hball hz_ball)))

end RealLineObstruction

end Papers.arxiv_2312_03197
