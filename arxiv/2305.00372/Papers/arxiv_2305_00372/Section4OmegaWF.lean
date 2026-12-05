module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingguo Li, Hualin Miao, "The core
   compactly generated topology", arXiv:2305.00372, https://arxiv.org/abs/2305.00372v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_00372/README.md.
-/

public import PaperLib.Topology.Convenient.CoreCompactGenerated
public import PaperLib.Topology.DomainTopology.WellFilterification
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Section 4: The Core Compactly Generated Topology of $\omega$-Well-Filtered Spaces

Formalizes all results of Section 4 of Qingguo Li and Hualin Miao,
*"The core compactly generated topology"* (`arXiv:2305.00372`):

- `lemma_omega_well_filtered`: if $(X, \tau)$ is an $\omega$-well-filtered space, then its core
  compactly generated topology $\mathcal{C}X$ is again $\omega$-well-filtered.
- `StandardOmegaWellFilterification` and `standardOmegaWellFilterificationUnit`: the standard
  $\omega$-well-filterification $(X^{\omega\text{-}w}, \eta_X^{\omega\text{-}w})$ of a $T_0$ space.
- `proposition_omega_continuous`: every continuous map $f : X \to Y$ between $\omega$-well-filtered
  $T_0$ spaces preserves $\sup A$ for every $A \in WD_\omega(X)$.
- `theorem_omega_well_filterification`: if $X$ is a core compactly generated $T_0$ space, then its
  standard $\omega$-well-filterification $X^{\omega\text{-}w}$ is again core compactly generated.

## Source correspondence

-  (`main.tex`, lines 345–373):
  `Papers.arxiv_2305_00372.lemma_omega_well_filtered`.
- Standard $\omega$-well-filterification (`main.tex`, lines 377–382):
  `Papers.arxiv_2305_00372.StandardOmegaWellFilterification`,
  `Papers.arxiv_2305_00372.standardOmegaWellFilterificationUnit`.
-  (`main.tex`, lines 383–388):
  `Papers.arxiv_2305_00372.proposition_omega_continuous`.
-  (`main.tex`, lines 389–398):
  `Papers.arxiv_2305_00372.theorem_omega_well_filterification`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_00372

open Topology TopologicalSpace

public section

section OmegaWellFilteredSection

universe u

/-- For any $\omega$-well-filtered topological space $(X, \tau)$, the core compactly generated
topology $\mathcal{C}X$ on $X$ is again $\omega$-well-filtered. -/
theorem lemma_omega_well_filtered (X : Type u) [tX : TopologicalSpace X]
    [IsOmegaWellFilteredSpace X] :
    @IsOmegaWellFilteredSpace X (TopologicalSpace.coreCompactlyGenerated.{u} X) := by
  classical
  rw [@isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet X
    (TopologicalSpace.coreCompactlyGenerated.{u} X)]
  intro A hA_ccg
  by_contra hno_gen
  push Not at hno_gen
  obtain ⟨_, K, hKanti, _, hAcl_min⟩ :=
    (@isKFOmegaSet_iff_exists_antitone X
      (TopologicalSpace.coreCompactlyGenerated.{u} X) A).mp hA_ccg
  let A_ccg : Set X := @closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A
  have hx_exists : ∀ n : ℕ, ∃ x : X, x ∈ A_ccg ∩ K n := fun n ↦
    hAcl_min.prop.2 (K n) (Set.mem_range_self n)
  let x : ℕ → X := fun n ↦ Classical.choose (hx_exists n)
  have hx_mem : ∀ n : ℕ, x n ∈ A_ccg ∩ K n := fun n ↦ Classical.choose_spec (hx_exists n)
  let H : Set X := Set.range x
  have hHA_sub : H ⊆ A_ccg := by
    rintro _ ⟨n, rfl⟩
    exact (hx_mem n).1
  have hcl_H : @closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H = A_ccg := by
    refine Set.Subset.antisymm ?_ ?_
    · exact @closure_minimal X (TopologicalSpace.coreCompactlyGenerated.{u} X) H A_ccg hHA_sub
        (@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A)
    · have hhit : @closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H ∈
          @hitCloseds X (TopologicalSpace.coreCompactlyGenerated.{u} X) (Set.range K) := by
        refine ⟨@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H, ?_⟩
        rintro _ ⟨n, rfl⟩
        exact ⟨x n, @subset_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H (x n)
          (Set.mem_range_self n), (hx_mem n).2⟩
      have hsub_cl : @closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H ⊆ A_ccg :=
        @closure_minimal X (TopologicalSpace.coreCompactlyGenerated.{u} X) H A_ccg hHA_sub
          (@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A)
      exact (hAcl_min.eq_of_subset hhit hsub_cl) ▸ Set.Subset.rfl
  have hid_cont : @Continuous X X (TopologicalSpace.coreCompactlyGenerated.{u} X) tX id :=
    continuous_id_iff_le.mpr (TopologicalSpace.coreCompactlyGenerated_le X)
  have hA_tau : IsKFOmegaSet (id '' A) :=
    @IsKFOmegaSet.image X (TopologicalSpace.coreCompactlyGenerated.{u} X) X tX id hid_cont A hA_ccg
  rw [Set.image_id] at hA_tau
  obtain ⟨s, hs_gen⟩ := isOmegaWellFilteredSpace_iff_forall_isKFOmegaSet.mp
    ‹IsOmegaWellFilteredSpace X› hA_tau
  have hclaim1 : s ∈ closure H := by
    rw [mem_closure_iff]
    intro U hU hsU
    have hs_clA : s ∈ closure A := hs_gen.def ▸ subset_closure (Set.mem_singleton s)
    obtain ⟨a, haU, haA⟩ := mem_closure_iff.mp hs_clA U hU hsU
    have hU_ccg : @IsOpen X (TopologicalSpace.coreCompactlyGenerated.{u} X) U :=
      TopologicalSpace.coreCompactlyGenerated_le X U hU
    have ha_cl : a ∈ @closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) H := by
      rw [hcl_H]
      exact @subset_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A a haA
    exact (@mem_closure_iff X (TopologicalSpace.coreCompactlyGenerated.{u} X) (s := H)
      (x := a)).mp ha_cl U hU_ccg haU
  have hclaim2 : ∀ U : Set X, IsOpen U → (U ∩ H).Nonempty → {n : ℕ | x n ∉ U}.Finite := by
    intro U hU hUH
    by_contra hinf
    have hU_ccg : @IsOpen X (TopologicalSpace.coreCompactlyGenerated.{u} X) U :=
      TopologicalSpace.coreCompactlyGenerated_le X U hU
    have hhit_diff : A_ccg \ U ∈
        @hitCloseds X (TopologicalSpace.coreCompactlyGenerated.{u} X) (Set.range K) := by
      refine ⟨@IsClosed.sdiff X A_ccg U (TopologicalSpace.coreCompactlyGenerated.{u} X)
        (@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A) hU_ccg, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hex_ge : ∃ m ≥ n, x m ∉ U := by
        by_contra hno
        push Not at hno
        exact hinf ((Set.finite_lt_nat n).subset fun m (hm : x m ∉ U) ↦
          not_le.mp fun hge ↦ hm (hno m hge))
      obtain ⟨m, hmn, hxmU⟩ := hex_ge
      exact ⟨x m, ⟨(hx_mem m).1, hxmU⟩, hKanti hmn (hx_mem m).2⟩
    have hAccg_eq : A_ccg \ U = A_ccg := hAcl_min.eq_of_subset hhit_diff Set.sdiff_subset
    obtain ⟨_, haU, ⟨n, rfl⟩⟩ := hUH
    exact ((hAccg_eq.symm.subset (hx_mem n).1).2) haU
  let P := ULift.{u} (OnePoint ℕ)
  have : CompactSpace P := Homeomorph.ulift.symm.compactSpace
  have : T2Space P := Homeomorph.ulift.isEmbedding.t2Space
  let f₀ : OnePoint ℕ → X := fun q ↦ OnePoint.elim q s x
  let ρ : P → X := fun p ↦ f₀ p.down
  have hf₀_cont : Continuous f₀ := by
    rw [continuous_def]
    intro U hU
    rw [OnePoint.isOpen_def]
    refine ⟨fun hinf ↦ ?_, isOpen_discrete _⟩
    have hsU : s ∈ U := hinf
    have hUH : (U ∩ H).Nonempty := (mem_closure_iff.mp hclaim1) U hU hsU
    have hfin : {n : ℕ | x n ∉ U}.Finite := hclaim2 U hU hUH
    rw [isCompact_iff_finite]
    convert hfin using 1
    ext n
    change ¬ x n ∈ U ↔ _
    rfl
  have hρ_cont : Continuous ρ := hf₀_cont.comp Homeomorph.ulift.continuous
  have hs_not_Accg : s ∉ A_ccg := by
    intro hsA
    apply hno_gen s
    rw [@isGenericPoint_def X (TopologicalSpace.coreCompactlyGenerated.{u} X)]
    refine Set.Subset.antisymm
      (@closure_minimal X (TopologicalSpace.coreCompactlyGenerated.{u} X) {s} A_ccg
        (Set.singleton_subset_iff.mpr hsA)
        (@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A)) ?_
    intro a ha
    have hsa : s ⤳ a := by
      rw [specializes_iff_mem_closure, hs_gen.def]
      have hAccg_sub : A_ccg ⊆ closure A :=
        @closure_minimal X (TopologicalSpace.coreCompactlyGenerated.{u} X) A (closure A)
          subset_closure
          (@IsClosed.preimage X X (TopologicalSpace.coreCompactlyGenerated.{u} X) tX id
            hid_cont (closure A) isClosed_closure)
      exact hAccg_sub ha
    have hsa_ccg : @Specializes X (TopologicalSpace.coreCompactlyGenerated.{u} X) s a :=
      specializes_coreCompactlyGenerated_iff.mpr hsa
    rwa [← @specializes_iff_mem_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X)]
  have hAccg_compl_open : @IsOpen X (TopologicalSpace.coreCompactlyGenerated.{u} X) (A_ccgᶜ) :=
    (@isClosed_closure X (TopologicalSpace.coreCompactlyGenerated.{u} X) A).isOpen_compl
  have hpre_open : IsOpen (ρ ⁻¹' (A_ccgᶜ)) :=
    (isOpen_coreCompactlyGenerated_iff.mp hAccg_compl_open) P ρ hρ_cont
  have hpre_down_open : IsOpen (f₀ ⁻¹' (A_ccgᶜ)) := by
    have heq : f₀ ⁻¹' (A_ccgᶜ) = ULift.up ⁻¹' (ρ ⁻¹' (A_ccgᶜ)) := rfl
    rw [heq]
    exact hpre_open.preimage Homeomorph.ulift.symm.continuous
  rw [OnePoint.isOpen_def, isCompact_iff_finite] at hpre_down_open
  have hfin_compl : (OnePoint.some ⁻¹' (f₀ ⁻¹' (A_ccgᶜ)))ᶜ.Finite :=
    hpre_down_open.1 hs_not_Accg
  have hex_n : ∃ n : ℕ, x n ∉ A_ccg := by
    by_contra hno
    push Not at hno
    have huniv_sub : (Set.univ : Set ℕ) ⊆ (OnePoint.some ⁻¹' (f₀ ⁻¹' (A_ccgᶜ)))ᶜ := by
      intro n _ hmem
      exact hmem (hno n)
    exact Set.infinite_univ (hfin_compl.subset huniv_sub)
  obtain ⟨n, hxn⟩ := hex_n
  exact hxn (hx_mem n).1

/-- The standard $\omega$-well-filterification
$X^{\omega\text{-}w} = \{A \subseteq X \mid A \in \mathbf{WD}_\omega(X)\}$ of a $T_0$ space $X$,
topologized by $U^{\omega\text{-}w} = \{A \in X^{\omega\text{-}w} \mid A \cap U \neq \emptyset\}$
for open $U \subseteq X$. -/
abbrev StandardOmegaWellFilterification (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.kfOmega.{u}.Completion X

/-- The canonical unit $\eta_X^{\omega\text{-}w} : X \to X^{\omega\text{-}w}$,
$x \mapsto \mathrm{cl}(\{x\})$. -/
def standardOmegaWellFilterificationUnit (X : Type u) [TopologicalSpace X] [T0Space X] :
    X → StandardOmegaWellFilterification X :=
  SubsetSelection.Completion.unit SubsetSelection.kfOmega.{u}

/-- Unfolding equation for `standardOmegaWellFilterificationUnit`. -/
theorem standardOmegaWellFilterificationUnit_def (X : Type u) [TopologicalSpace X] [T0Space X] :
    standardOmegaWellFilterificationUnit X =
      SubsetSelection.Completion.unit SubsetSelection.kfOmega.{u} := by
  rfl

@[simp]
theorem standardOmegaWellFilterificationUnit_carrier {X : Type u} [TopologicalSpace X] [T0Space X]
    (x : X) :
    (standardOmegaWellFilterificationUnit X x).carrier = closure ({x} : Set X) :=
  SubsetSelection.Completion.unit_carrier SubsetSelection.kfOmega.{u} x

private lemma isLUB_specialization_of_isGenericPoint_closure {X : Type u} [TopologicalSpace X]
    {A : Set X} {xA : X} (hxA : IsGenericPoint xA (closure A)) :
    IsLUB (Specialization.toEquiv '' A) (Specialization.toEquiv xA) := by
  constructor
  · rintro _ ⟨a, haA, rfl⟩
    change xA ⤳ a
    rw [specializes_iff_mem_closure, hxA.def]
    exact subset_closure haA
  · intro t ht
    change Specialization.ofEquiv t ⤳ xA
    rw [specializes_iff_mem_closure]
    have hAsub : A ⊆ closure ({Specialization.ofEquiv t} : Set X) := by
      intro a haA
      rw [← specializes_iff_mem_closure]
      exact ht (Set.mem_image_of_mem _ haA)
    have hcl : closure A ⊆ closure ({Specialization.ofEquiv t} : Set X) :=
      closure_minimal hAsub isClosed_closure
    exact hcl (hxA.def ▸ subset_closure (Set.mem_singleton xA))

private lemma continuous_preserves_genericPoint_closure {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space Y] {f : X → Y} (hf : Continuous f) {A : Set X}
    {xA : X} (hxA : IsGenericPoint xA (closure A))
    {yFA : Y} (hyFA : IsGenericPoint yFA (closure (f '' A))) :
    f xA = yFA ∧ IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv (f xA)) := by
  have hlub : IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv (f xA)) := by
    constructor
    · rintro _ ⟨_, ⟨a, haA, rfl⟩, rfl⟩
      change f xA ⤳ f a
      refine Specializes.map ?_ hf
      rw [specializes_iff_mem_closure, hxA.def]
      exact subset_closure haA
    · intro t ht
      change Specialization.ofEquiv t ⤳ f xA
      rw [specializes_iff_mem_closure]
      have hAsub : A ⊆ f ⁻¹' closure ({Specialization.ofEquiv t} : Set Y) := by
        intro a haA
        rw [Set.mem_preimage, ← specializes_iff_mem_closure]
        exact ht ⟨f a, ⟨a, haA, rfl⟩, rfl⟩
      have hcl : closure A ⊆ f ⁻¹' closure ({Specialization.ofEquiv t} : Set Y) :=
        closure_minimal hAsub (isClosed_closure.preimage hf)
      apply hcl
      rw [← hxA.def]
      exact subset_closure (Set.mem_singleton xA)
  have hgen_fxA : IsGenericPoint (f xA) (closure (f '' A)) := by
    rw [isGenericPoint_def]
    refine Set.Subset.antisymm ?_ ?_
    · have hfxA_cl : f xA ∈ closure (f '' A) := by
        have hmem : xA ∈ closure A := hxA.def ▸ subset_closure (Set.mem_singleton xA)
        exact image_closure_subset_closure_image hf ⟨xA, hmem, rfl⟩
      exact closure_minimal (Set.singleton_subset_iff.mpr hfxA_cl) isClosed_closure
    · refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨a, haA, rfl⟩
      rw [← specializes_iff_mem_closure]
      exact hlub.1 ⟨f a, ⟨a, haA, rfl⟩, rfl⟩
  exact ⟨hgen_fxA.eq hyFA, hlub⟩

/-- Let $X, Y$ be $\omega$-well-filtered $T_0$ spaces and let $f : X \to Y$ be continuous. For
every $\omega$-well-filtered determined subset $A \in WD_\omega(X)$, $\sup A$ exists in $X$ (as
the generic point of $\mathrm{cl}(A)$ and least upper bound in the specialization order) and
$f(\sup A) = \sup f(A)$ in $Y$. -/
theorem proposition_omega_continuous (X Y : Type u) [TopologicalSpace X] [T0Space X]
    [IsOmegaWellFilteredSpace X] [TopologicalSpace Y] [T0Space Y] [IsOmegaWellFilteredSpace Y]
    {f : X → Y} (hf : Continuous f) {A : Set X} (hA : SubsetSelection.kfOmega.{u}.IsHDetermined A) :
    (∃ xA : X,
        IsGenericPoint xA (closure A) ∧
          IsLUB (Specialization.toEquiv '' A) (Specialization.toEquiv xA) ∧
          IsGenericPoint (f xA) (closure (f '' A)) ∧
          IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv (f xA))) ∧
      ∀ xA : X, IsLUB (Specialization.toEquiv '' A) (Specialization.toEquiv xA) →
        IsLUB (Specialization.toEquiv '' (f '' A)) (Specialization.toEquiv (f xA)) := by
  have hX : SubsetSelection.kfOmega.{u}.IsHSober X :=
    SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr inferInstance
  have hY : SubsetSelection.kfOmega.{u}.IsHSober Y :=
    SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr inferInstance
  obtain ⟨x₀, hx₀⟩ := hA X hX id continuous_id
  rw [Set.image_id] at hx₀
  obtain ⟨y₀, hy₀⟩ := hA Y hY f hf
  obtain ⟨hfx₀_eq, hlub_f⟩ := continuous_preserves_genericPoint_closure hf hx₀ hy₀
  have hlub_x₀ : IsLUB (Specialization.toEquiv '' A) (Specialization.toEquiv x₀) :=
    isLUB_specialization_of_isGenericPoint_closure hx₀
  have hgen_fx₀ : IsGenericPoint (f x₀) (closure (f '' A)) := hfx₀_eq.symm ▸ hy₀
  refine ⟨⟨x₀, hx₀, hlub_x₀, hgen_fx₀, hlub_f⟩, fun xA hxA ↦ ?_⟩
  have hx_eq : xA = x₀ := Specialization.toEquiv.injective (hxA.unique hlub_x₀)
  rwa [hx_eq]

/-- Let $X$ be a core compactly generated $T_0$ space. Then the standard
$\omega$-well-filterification $X^{\omega\text{-}w}$ of $X$ is again a core compactly generated
space. -/
theorem theorem_omega_well_filterification {X : Type u} [TopologicalSpace X] [T0Space X]
    [CoreCompactlyGeneratedSpace X] :
    CoreCompactlyGeneratedSpace (StandardOmegaWellFilterification X) := by
  let W := StandardOmegaWellFilterification X
  let η : X → W := standardOmegaWellFilterificationUnit X
  have _ : IsOmegaWellFilteredSpace W := isOmegaWellFilteredSpace_completion_kfOmega X
  have hη_cont : Continuous η :=
    SubsetSelection.Completion.continuous_unit SubsetSelection.kfOmega.{u}
  have hWccg_owf : @IsOmegaWellFilteredSpace W (TopologicalSpace.coreCompactlyGenerated.{u} W) :=
    lemma_omega_well_filtered W
  have hWccg_t0 : @T0Space W (TopologicalSpace.coreCompactlyGenerated.{u} W) :=
    t0Space_coreCompactlyGenerated
  have hη_cont_ccg : @Continuous X W _ (TopologicalSpace.coreCompactlyGenerated.{u} W) η := by
    refine @continuous_from_uCoreCompactlyGeneratedSpace.{u} X W _
      (TopologicalSpace.coreCompactlyGenerated.{u} W) _ η fun C g ↦ ?_
    rw [continuous_def]
    intro U hU
    exact (isOpen_coreCompactlyGenerated_iff.mp hU) C.carrier (η ∘ g) (hη_cont.comp g.continuous)
  have hWccg_hsob :
      @SubsetSelection.IsHSober.{u} SubsetSelection.kfOmega.{u} W
        (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0 :=
    (@SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace W
      (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0).mpr hWccg_owf
  let fBar : W → W :=
    @SubsetSelection.Completion.lift.{u} X _ _ SubsetSelection.kfOmega.{u} W
      (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0 hWccg_hsob η hη_cont_ccg
  have hfBar_cont : @Continuous W W _ (TopologicalSpace.coreCompactlyGenerated.{u} W) fBar :=
    @SubsetSelection.Completion.continuous_lift.{u} X _ _ SubsetSelection.kfOmega.{u} W
      (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0 hWccg_hsob η hη_cont_ccg
  have hfBar_unit : ∀ x : X, fBar (η x) = η x := fun x ↦
    @SubsetSelection.Completion.lift_unit.{u} X _ _ SubsetSelection.kfOmega.{u} W
      (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0 hWccg_hsob η hη_cont_ccg x
  have hfBar_id : fBar = id := by
    funext A
    have hgen_W : IsGenericPoint A (closure (η '' A.carrier)) := by
      rw [isGenericPoint_def]
      change closure {A} = closure (standardOmegaWellFilterificationUnit X '' A.carrier)
      rw [standardOmegaWellFilterificationUnit_def,
        SubsetSelection.Completion.closure_image_unit_eq_subset
          SubsetSelection.isIrreducible_kfOmega A.isClosed,
        SubsetSelection.Completion.closure_singleton_eq_subset]
    have himg_eq : fBar '' (η '' A.carrier) = η '' A.carrier := by
      ext B
      simp only [Set.mem_image, exists_exists_and_eq_and, hfBar_unit]
    obtain ⟨B₀, hB₀⟩ := by
      let : TopologicalSpace W := TopologicalSpace.coreCompactlyGenerated.{u} W
      have : T0Space W := hWccg_t0
      exact A.isHDetermined W hWccg_hsob η hη_cont_ccg
    have hB₀_eq_A : B₀ = A := by
      have hcl_eq : @closure W (TopologicalSpace.coreCompactlyGenerated.{u} W) ({B₀} : Set W) =
          @closure W (TopologicalSpace.coreCompactlyGenerated.{u} W) (η '' A.carrier) :=
        @IsGenericPoint.def W (TopologicalSpace.coreCompactlyGenerated.{u} W) _ _ hB₀
      have hB₀_cl : closure ({B₀} : Set W) =
          @closure W (TopologicalSpace.coreCompactlyGenerated.{u} W) ({B₀} : Set W) := by
        ext C
        rw [← specializes_iff_mem_closure,
          ← @specializes_iff_mem_closure W (TopologicalSpace.coreCompactlyGenerated.{u} W),
          specializes_coreCompactlyGenerated_iff]
      have hsub1 : closure ({B₀} : Set W) ⊆ closure (η '' A.carrier) := by
        rw [hB₀_cl, hcl_eq]
        intro z hz
        rw [mem_closure_iff]
        intro U hU hzU
        exact (@mem_closure_iff W (TopologicalSpace.coreCompactlyGenerated.{u} W)
          (s := η '' A.carrier) (x := z)).mp hz U
          (TopologicalSpace.coreCompactlyGenerated_le W U hU) hzU
      have hsub2 : η '' A.carrier ⊆ closure ({B₀} : Set W) := by
        rw [hB₀_cl, hcl_eq]
        exact @subset_closure W (TopologicalSpace.coreCompactlyGenerated.{u} W) _
      have hB₀_le : B₀.carrier ⊆ A.carrier := by
        have hmem : B₀ ∈ closure ({B₀} : Set W) := subset_closure (Set.mem_singleton B₀)
        have hmem' := hsub1 hmem
        change B₀ ∈ closure (standardOmegaWellFilterificationUnit X '' A.carrier) at hmem'
        rw [standardOmegaWellFilterificationUnit_def,
          SubsetSelection.Completion.closure_image_unit_eq_subset
            SubsetSelection.isIrreducible_kfOmega A.isClosed] at hmem'
        exact hmem'
      have hA_le : A.carrier ⊆ B₀.carrier := by
        intro x hxA
        have hmem := hsub2 (Set.mem_image_of_mem η hxA)
        rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hmem
        have hmem' : (standardOmegaWellFilterificationUnit X x).carrier ⊆ B₀.carrier := hmem
        rw [standardOmegaWellFilterificationUnit_carrier] at hmem'
        exact hmem' (subset_closure (Set.mem_singleton x))
      ext : 1
      exact Set.Subset.antisymm hB₀_le hA_le
    rw [hB₀_eq_A] at hB₀
    have hB₀' : @IsGenericPoint W (TopologicalSpace.coreCompactlyGenerated.{u} W) A
        (@closure W (TopologicalSpace.coreCompactlyGenerated.{u} W)
          (fBar '' (η '' A.carrier))) := by
      rwa [himg_eq]
    exact (@continuous_preserves_genericPoint_closure W W _
      (TopologicalSpace.coreCompactlyGenerated.{u} W) hWccg_t0 fBar hfBar_cont
      (η '' A.carrier) A hgen_W A hB₀').1
  refine coreCompactlyGeneratedSpace_iff_isOpen.mpr fun U hU ↦ ?_
  have hU_ccg : @IsOpen W (TopologicalSpace.coreCompactlyGenerated.{u} W) U :=
    isOpen_coreCompactlyGenerated_iff.mpr fun C _ _ g hg ↦ hU (CoreCompactCat.of C) ⟨g, hg⟩
  have hpre : IsOpen (fBar ⁻¹' U) :=
    @Continuous.isOpen_preimage W W _ (TopologicalSpace.coreCompactlyGenerated.{u} W) fBar
      hfBar_cont U hU_ccg
  rwa [hfBar_id] at hpre

end OmegaWellFilteredSection

end

end Papers.arxiv_2305_00372
