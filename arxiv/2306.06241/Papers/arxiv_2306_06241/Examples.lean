module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241v2, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.WithTopology
public import Papers.arxiv_2306_06241.Ccc

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module provides concrete topological-group examples accompanying the formalization of
Evgenii Reznichenko, *Almost paratopological groups* (`arXiv:2306.06241v2`):

1. **Non-$T_1$ topological-group counterexample** (`CounterexampleRealPerm2Group`,
   `counterexample_without_t1`): the product $G = (\mathbb{R}, +, \bot) \times (S_2, \top)$ of the
   uncountable discrete additive real group with the two-element indiscrete group is a regular
   non-$T_1$ topological group (hence quasitopological, almost paratopological, and endowed with a
   separately continuous Mal'tsev operation) such that both $G$ and $G \times G$ are
   $\Sigma$-spaces with countable extent, yet $G$ admits no countable network modulo closed
   countably compact sets, fails property $\mathrm{(U_s)}$, and fails to be $\omega$-cellular.
   This demonstrates that the $T_1$ hypothesis cannot be dropped from the forward direction of
   Statement 1, Proposition 8, Theorem 7, Theorem 8, or Theorem 9.

2. **Intended-domain non-vacuity witnesses**:
   - `nonvacuity_compact_almostParatopological`: the unit circle `Circle` as a nontrivial compact
     regular $T_1$ $\omega$-cellular topological and almost paratopological group;
   - `nonvacuity_sigma_maltsev_group`: the real unit group `ℝˣ` as a nontrivial non-compact regular
     $T_1$ $\sigma$-compact topological group satisfying all Lindelöf $\Sigma$, closely
     $\sigma$-countably compact, $\Sigma$-space, countable-extent, Mal'tsev, $\mathrm{(U_s)}$,
     and $\omega$-cellularity hypotheses on both `ℝˣ` and `ℝˣ × ℝˣ`;
   - `nonvacuity_topologyPreserving_hom`: the first projection
     `Circle × WithTopology (Equiv.Perm (Fin 2)) ⊤ →* Circle` as a non-injective topology-preserving
     group homomorphism with nontrivial kernel.

3. **Basis-generated symmetrized topology counterexample** (`UpperIntGroup`,
   `upperIntGroup_paratopological_t0_not_topological`, `symBasis_not_closed_under_union`):
   the additive group $\mathbb{Z}$ with the upper-set topology $\tau_{\mathrm{upper}}$ is a $T_0$
   paratopological group (not a topological group) for which the literal family
   $\{U \cap V^{-1} : U, V \in \tau\}$ (`apt.tex:103`) is not closed under binary unions, so
   `symTopology` genuinely requires `TopologicalSpace.generateFrom`.

## Main declarations

- `CounterexampleRealPerm2Group`, `counterexample_without_t1`
- `nonvacuity_compact_almostParatopological`
- `nonvacuity_sigma_maltsev_group`
- `nonvacuity_topologyPreserving_hom`
- `UpperIntGroup`, `upperIntGroup_paratopological_t0_not_topological`,
  `symBasis_not_closed_under_union`
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2306_06241

/-! ### Section 1: Non-$T_1$ topological-group counterexample -/

/-- The product of the discrete real group $(\mathbb{R}, +, \bot)$ and the indiscrete symmetric
group $(S_2, \top)$, used as a regular non-$T_1$ topological-group counterexample. -/
abbrev CounterexampleRealPerm2Group :=
  WithTopology (Multiplicative ℝ) ⊥ × WithTopology (Equiv.Perm (Fin 2)) ⊤

/-- Group structure on `WithTopology (Multiplicative ℝ) ⊥` transported along
`WithTopology.equiv`. -/
scoped instance instGroupDiscreteReal : Group (WithTopology (Multiplicative ℝ) ⊥) :=
  (WithTopology.equiv (X := Multiplicative ℝ) (t := ⊥)).group

/-- Group structure on `WithTopology (Equiv.Perm (Fin 2)) ⊤` transported along
`WithTopology.equiv`. -/
scoped instance instGroupIndiscretePerm2 : Group (WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
  (WithTopology.equiv (X := Equiv.Perm (Fin 2)) (t := ⊤)).group

private lemma discreteTopology_withTopology_bot (α : Type*) :
    DiscreteTopology (WithTopology α ⊥) := by
  refine ⟨TopologicalSpace.ext (funext fun s ↦ propext ?_)⟩
  rw [WithTopology.isOpen_iff]
  exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

private lemma indiscreteTopology_withTopology_top (β : Type*) :
    IndiscreteTopology (WithTopology β ⊤) := by
  refine ⟨TopologicalSpace.ext (funext fun s ↦ propext ?_)⟩
  rw [WithTopology.isOpen_iff, TopologicalSpace.isOpen_top_iff, TopologicalSpace.isOpen_top_iff]
  constructor
  · rintro (h | h)
    · left
      ext x
      have := Set.ext_iff.1 h (WithTopology.ofTopology x)
      simpa using this
    · right
      ext x
      have := Set.ext_iff.1 h (WithTopology.ofTopology x)
      simpa using this
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma regularSpace_of_indiscreteTopology {β : Type*} [TopologicalSpace β]
    [IndiscreteTopology β] : RegularSpace β := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun b s hs ↦ ?_
  rw [IndiscreteTopology.nhds_eq, Filter.mem_top] at hs
  exact ⟨Set.univ, Filter.univ_mem, isClosed_univ, by rw [hs]⟩

private lemma isCompact_univ_of_indiscreteTopology {β : Type*} [TopologicalSpace β]
    [IndiscreteTopology β] : IsCompact (Set.univ : Set β) := by
  refine isCompact_iff_finite_subcover.2 fun U hUo hcov ↦ ?_
  rcases isEmpty_or_nonempty β with hE | ⟨⟨b⟩⟩
  · exact ⟨∅, fun x _ ↦ (isEmptyElim x)⟩
  · obtain ⟨i, hbi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ b))
    refine ⟨{i}, ?_⟩
    rcases (IndiscreteTopology.isOpen_iff (U i)).1 (hUo i) with hEmpty | hUniv
    · rw [hEmpty] at hbi
      exact hbi.elim
    · simp [hUniv]

private lemma indiscreteTopology_prod {β₁ β₂ : Type*} [TopologicalSpace β₁] [TopologicalSpace β₂]
    [IndiscreteTopology β₁] [IndiscreteTopology β₂] : IndiscreteTopology (β₁ × β₂) := by
  refine IndiscreteTopology.of_forall_inseparable fun x y ↦ ?_
  have h1 : Inseparable x.1 y.1 := by
    rw [Inseparable, IndiscreteTopology.nhds_eq, IndiscreteTopology.nhds_eq]
  have h2 : Inseparable x.2 y.2 := by
    rw [Inseparable, IndiscreteTopology.nhds_eq, IndiscreteTopology.nhds_eq]
  exact h1.prod h2

private lemma isSigmaSpace_prod_discrete_indiscrete {A B : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [IndiscreteTopology B] :
    IsSigmaSpace (A × B) := by
  rw [isSigmaSpace_iff]
  let 𝒞 : Set (Set (A × B)) := Set.range fun a : A ↦ ({a} : Set A) ×ˢ (Set.univ : Set B)
  refine ⟨fun _ ↦ 𝒞, 𝒞, ?_, ?_, ?_, ?_⟩
  · intro _ x
    let U : Set (A × B) := ({x.1} : Set A) ×ˢ (Set.univ : Set B)
    have hUo : IsOpen U := (isOpen_discrete {x.1}).prod isOpen_univ
    refine ⟨U, hUo.mem_nhds ⟨Set.mem_singleton x.1, Set.mem_univ x.2⟩, ?_⟩
    have hsub : {s : ↥𝒞 | ((s : Set (A × B)) ∩ U).Nonempty} ⊆
        {⟨U, ⟨x.1, rfl⟩⟩} := by
      rintro ⟨_, ⟨a, rfl⟩⟩ ⟨⟨a', b'⟩, ⟨ha', _⟩, ⟨hx', _⟩⟩
      simp only [Set.mem_singleton_iff] at ha' hx' ⊢
      apply Subtype.ext
      dsimp only [U]
      rw [← ha', hx']
    exact (Set.finite_singleton _).subset hsub
  · rintro _ ⟨a, rfl⟩
    exact ⟨(isClosed_discrete {a}).prod isClosed_univ,
      (isCompact_singleton.prod isCompact_univ_of_indiscreteTopology).isCountablyCompact⟩
  · ext ⟨a, b⟩
    simp only [𝒞, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a, rfl⟩⟩
  · intro C hC U _ hCU
    exact ⟨C, Set.mem_iUnion.2 ⟨0, hC⟩, Set.Subset.rfl, hCU⟩

private lemma hasCountableExtent_prod_discrete_indiscrete {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [IndiscreteTopology B] [Nontrivial B] :
    HasCountableExtent (A × B) := by
  rw [hasCountableExtent_iff]
  intro D hD hDisc
  have hDempty : D = ∅ := by
    by_contra hne
    obtain ⟨⟨a, b₁⟩, h1⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨b₂, hb₂⟩ := exists_ne b₁
    have hmem_fiber : ∀ U : Set (A × B), IsOpen U → ∀ x y : B, (a, x) ∈ U → (a, y) ∈ U := by
      intro U hUo x y hax
      have hpre : IsOpen ((fun b : B ↦ (a, b)) ⁻¹' U) :=
        hUo.preimage (continuous_const.prodMk continuous_id)
      rcases (IndiscreteTopology.isOpen_iff _).1 hpre with hE | hUniv
      · exfalso
        have : x ∈ (∅ : Set B) := hE ▸ hax
        exact this
      · change y ∈ (fun b : B ↦ (a, b)) ⁻¹' U
        rw [hUniv]
        exact Set.mem_univ y
    have h2 : (a, b₂) ∈ D := by
      by_contra h2not
      exact h2not (hmem_fiber Dᶜ hD.isOpen_compl b₂ b₁ h2not |> fun h ↦ (h h1).elim)
    have hopenD : IsOpen ({⟨(a, b₁), h1⟩} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at hopenD
    obtain ⟨U, hUo, hUeq⟩ := hopenD
    have h1U : (a, b₁) ∈ U := by
      have : (⟨(a, b₁), h1⟩ : D) ∈ ({⟨(a, b₁), h1⟩} : Set D) := rfl
      rw [← hUeq] at this
      exact this
    have h2U : (a, b₂) ∈ U := hmem_fiber U hUo b₁ b₂ h1U
    have h2eq : (⟨(a, b₂), h2⟩ : D) ∈ ({⟨(a, b₁), h1⟩} : Set D) := by
      rw [← hUeq]
      exact h2U
    exact hb₂ (congrArg (fun p : D ↦ p.1.2) (Set.mem_singleton_iff.1 h2eq))
  rw [hDempty]
  exact Set.countable_empty

private lemma isSigmaSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hY : IsSigmaSpace Y) : IsSigmaSpace X := by
  rw [isSigmaSpace_iff]
  obtain ⟨𝒮, 𝒞, h𝒮lf, h𝒞, hcov, hnet⟩ := isSigmaSpace_iff.1 hY
  refine ⟨fun n ↦ (Set.preimage e) '' (𝒮 n), (Set.preimage e) '' 𝒞, ?_, ?_, ?_, ?_⟩
  · intro n x
    obtain ⟨U, hxU, hfinU⟩ := h𝒮lf n (e x)
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hxU, ?_⟩
    let inj : {s : ↥((Set.preimage e) '' (𝒮 n)) | ((s : Set X) ∩ (e ⁻¹' U)).Nonempty} →
        {s : ↥(𝒮 n) | ((s : Set Y) ∩ U).Nonempty} := fun s ↦
      ⟨⟨Classical.choose s.1.2, (Classical.choose_spec s.1.2).1⟩, by
        obtain ⟨y, hyS, hyU⟩ := s.2
        refine ⟨e y, ?_, hyU⟩
        rw [← (Classical.choose_spec s.1.2).2] at hyS
        exact hyS⟩
    have := hfinU.to_subtype
    refine Finite.of_injective inj ?_
    intro S₁ S₂ h
    ext1
    apply Subtype.ext
    rw [← (Classical.choose_spec S₁.1.2).2, ← (Classical.choose_spec S₂.1.2).2]
    exact congrArg (fun z : {s : ↥(𝒮 n) | ((s : Set Y) ∩ U).Nonempty} ↦
      (e ⁻¹' (z.1 : Set Y) : Set X)) h
  · rintro _ ⟨C, hC, rfl⟩
    refine ⟨(h𝒞 C hC).1.preimage e.continuous, ?_⟩
    have hpre : e ⁻¹' C = e.symm '' C := by
      ext x
      exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
        fun ⟨y, hyC, hy⟩ ↦ by change e x ∈ C; rw [← hy, e.apply_symm_apply]; exact hyC⟩
    rw [hpre]
    exact (h𝒞 C hC).2.image e.symm.continuous
  · ext x
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hx : e x ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ _
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
    exact ⟨e ⁻¹' C, ⟨C, hC, rfl⟩, hxC⟩
  · rintro _ ⟨C, hC, rfl⟩ U hUo hCU
    have hVopen : IsOpen (e '' U) := e.isOpenMap U hUo
    have hCV : C ⊆ e '' U := by
      intro y hyC
      exact ⟨e.symm y, hCU (by simpa using hyC), e.apply_symm_apply y⟩
    obtain ⟨S, hS_mem, hCS, hSV⟩ := hnet hC hVopen hCV
    obtain ⟨n, hSn⟩ := Set.mem_iUnion.1 hS_mem
    refine ⟨e ⁻¹' S, Set.mem_iUnion.2 ⟨n, S, hSn, rfl⟩, Set.preimage_mono hCS, ?_⟩
    intro x hxS
    obtain ⟨x', hx'U, hxx'⟩ := hSV hxS
    rwa [← e.injective hxx']

private lemma hasCountableExtent_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hY : HasCountableExtent Y) :
    HasCountableExtent X :=
  (Homeomorph.hasCountableExtent_iff e).2 hY

private lemma isOpen_of_isClosed_prod_discrete_indiscrete {A B : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [IndiscreteTopology B] {C : Set (A × B)}
    (hC : IsClosed C) : IsOpen C := by
  have heq : C = Prod.fst ⁻¹' (Prod.fst '' C) := by
    refine Set.Subset.antisymm (fun p hp ↦ ⟨p, hp, rfl⟩) ?_
    rintro ⟨a, b⟩ ⟨⟨a', b'⟩, hp', rfl⟩
    by_contra hnot
    have hpre : IsOpen ((fun y : B ↦ (a', y)) ⁻¹' Cᶜ) :=
      hC.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    rcases (IndiscreteTopology.isOpen_iff _).1 hpre with hE | hUniv
    · exact (hE ▸ hnot : b ∈ (∅ : Set B))
    · have : b' ∈ (fun y : B ↦ (a', y)) ⁻¹' Cᶜ := by
        rw [hUniv]
        exact Set.mem_univ b'
      exact this hp'
  rw [heq]
  exact (isOpen_discrete (Prod.fst '' C)).preimage continuous_fst

private lemma finite_of_isCountablyCompact_discrete {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {K : Set A} (hK : IsCountablyCompact K) : K.Finite := by
  by_contra hinf
  obtain ⟨a, _, ha_acc⟩ := hK.exists_accPt_of_infinite Set.Subset.rfl hinf
  have hnhds : ({a} : Set A) ∈ 𝓝 a := (isOpen_discrete {a}).mem_nhds (Set.mem_singleton a)
  obtain ⟨y, hy⟩ := accPt_iff_nhds.1 ha_acc {a} hnhds
  exact hy.2 (Set.mem_singleton_iff.1 hy.1.1)

private lemma nontrivial_perm_fin2 : Nontrivial (Equiv.Perm (Fin 2)) :=
  ⟨Equiv.swap 0 1, 1, fun h ↦ by
    have := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    simp at this⟩

private lemma not_countable_discrete_real :
    ¬ (Set.univ : Set (WithTopology (Multiplicative ℝ) ⊥)).Countable := by
  intro hcnt
  apply Cardinal.not_countable_real
  let f : ℝ → WithTopology (Multiplicative ℝ) ⊥ :=
    fun r ↦ WithTopology.toTopology ⊥ (Multiplicative.ofAdd r)
  have hf : Function.Injective f :=
    (WithTopology.equiv (X := Multiplicative ℝ) (t := ⊥)).symm.injective.comp
      Multiplicative.ofAdd.injective
  have hsub : (Set.univ : Set ℝ) ⊆ f ⁻¹' Set.univ := fun _ _ ↦ Set.mem_univ _
  exact (hcnt.preimage hf).mono hsub

/-- Counterexample without $T_1$: the product $G = (\mathbb{R}, +, \bot) \times (S_2, \top)$ is a
regular non-$T_1$ topological group (hence quasitopological, almost paratopological, and equipped
with a separately continuous Mal'tsev operation) such that both $G$ and $G \times G$ are
$\Sigma$-spaces with countable extent, yet $G$ admits no countable network modulo closed countably
compact sets, fails property $\mathrm{(U_s)}$, and fails to be $\omega$-cellular. -/
theorem counterexample_without_t1 :
    IsTopologicalGroup CounterexampleRealPerm2Group ∧
    SeparatelyContinuousMul CounterexampleRealPerm2Group ∧
    ContinuousInv CounterexampleRealPerm2Group ∧
    ContinuousMul CounterexampleRealPerm2Group ∧
    IsAlmostParatopologicalGroup CounterexampleRealPerm2Group ∧
    IsSeparatelyContinuousMaltsevOp (groupMaltsevOp CounterexampleRealPerm2Group) ∧
    RegularSpace CounterexampleRealPerm2Group ∧
    ¬ T1Space CounterexampleRealPerm2Group ∧
    IsSigmaSpace CounterexampleRealPerm2Group ∧
    HasCountableExtent CounterexampleRealPerm2Group ∧
    IsSigmaSpace (CounterexampleRealPerm2Group × CounterexampleRealPerm2Group) ∧
    HasCountableExtent
      (CounterexampleRealPerm2Group × CounterexampleRealPerm2Group) ∧
    (¬ ∃ (𝒞 𝒩 : Set (Set CounterexampleRealPerm2Group)),
      (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
      ⋃₀ 𝒞 = Set.univ ∧
      𝒩.Countable ∧
      TopologicalSpace.IsNetworkMod 𝒩 𝒞) ∧
    ¬ HasPropertyUs CounterexampleRealPerm2Group ∧
    ¬ IsOmegaCellular CounterexampleRealPerm2Group := by
  let _ : DiscreteTopology (WithTopology (Multiplicative ℝ) ⊥) :=
    discreteTopology_withTopology_bot (Multiplicative ℝ)
  let _ : IndiscreteTopology (WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
    indiscreteTopology_withTopology_top (Equiv.Perm (Fin 2))
  let _ : Nontrivial (WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
    let ⟨a, b, hab⟩ := nontrivial_perm_fin2
    ⟨WithTopology.toTopology ⊤ a, WithTopology.toTopology ⊤ b,
      fun h ↦ hab ((WithTopology.equiv (X := Equiv.Perm (Fin 2)) (t := ⊤)).symm.injective h)⟩
  let _ : RegularSpace (WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
    regularSpace_of_indiscreteTopology
  have hTG : IsTopologicalGroup CounterexampleRealPerm2Group := inferInstance
  have hSep : SeparatelyContinuousMul CounterexampleRealPerm2Group := inferInstance
  have hInv : ContinuousInv CounterexampleRealPerm2Group := inferInstance
  have hMul : ContinuousMul CounterexampleRealPerm2Group := inferInstance
  have hApt : IsAlmostParatopologicalGroup CounterexampleRealPerm2Group :=
    IsAlmostParatopologicalGroup.of_continuousMul
  have hMalt : IsSeparatelyContinuousMaltsevOp (groupMaltsevOp CounterexampleRealPerm2Group) :=
    isSeparatelyContinuousMaltsevOp_groupMaltsevOp CounterexampleRealPerm2Group
  have hReg : RegularSpace CounterexampleRealPerm2Group := inferInstance
  have hNotT1 : ¬ T1Space CounterexampleRealPerm2Group := by
    intro hT1
    obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne (WithTopology (Equiv.Perm (Fin 2)) ⊤)
    let x : CounterexampleRealPerm2Group := (1, b₁)
    have hcl : IsClosed ({x} : Set CounterexampleRealPerm2Group) := isClosed_singleton
    have hopen : IsOpen ({x} : Set CounterexampleRealPerm2Group) :=
      isOpen_of_isClosed_prod_discrete_indiscrete hcl
    have hpre : IsOpen ((fun b ↦ ((1 : WithTopology (Multiplicative ℝ) ⊥), b)) ⁻¹' {x}) :=
      hopen.preimage (continuous_const.prodMk continuous_id)
    rcases (IndiscreteTopology.isOpen_iff _).1 hpre with hE | hUniv
    · have : b₁ ∈ (∅ : Set (WithTopology (Equiv.Perm (Fin 2)) ⊤)) := hE ▸ rfl
      exact this
    · have : b₂ ∈ (fun b ↦ ((1 : WithTopology (Multiplicative ℝ) ⊥), b)) ⁻¹' {x} := by
        rw [hUniv]
        exact Set.mem_univ b₂
      exact hb (congrArg Prod.snd this).symm
  have hSigma : IsSigmaSpace CounterexampleRealPerm2Group :=
    isSigmaSpace_prod_discrete_indiscrete
  have hExt : HasCountableExtent CounterexampleRealPerm2Group :=
    hasCountableExtent_prod_discrete_indiscrete
  let eProd := Homeomorph.prodProdProdComm
    (WithTopology (Multiplicative ℝ) ⊥) (WithTopology (Equiv.Perm (Fin 2)) ⊤)
    (WithTopology (Multiplicative ℝ) ⊥) (WithTopology (Equiv.Perm (Fin 2)) ⊤)
  let _ : IndiscreteTopology
      (WithTopology (Equiv.Perm (Fin 2)) ⊤ × WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
    indiscreteTopology_prod
  have hSigma2 : IsSigmaSpace (CounterexampleRealPerm2Group × CounterexampleRealPerm2Group) :=
    isSigmaSpace_of_homeomorph eProd isSigmaSpace_prod_discrete_indiscrete
  have hExt2 : HasCountableExtent
      (CounterexampleRealPerm2Group × CounterexampleRealPerm2Group) :=
    hasCountableExtent_of_homeomorph eProd hasCountableExtent_prod_discrete_indiscrete
  have hNoNet : ¬ ∃ (𝒞 𝒩 : Set (Set CounterexampleRealPerm2Group)),
      (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
      ⋃₀ 𝒞 = Set.univ ∧
      𝒩.Countable ∧
      TopologicalSpace.IsNetworkMod 𝒩 𝒞 := by
    rintro ⟨𝒞, 𝒩, h𝒞, hcov, h𝒩cnt, hnet⟩
    have h𝒞sub : 𝒞 ⊆ 𝒩 := by
      intro C hC
      have hCo : IsOpen C := isOpen_of_isClosed_prod_discrete_indiscrete (h𝒞 C hC).1
      obtain ⟨S, hS𝒩, hCS, hSC⟩ := hnet hC hCo Set.Subset.rfl
      have hEq : C = S := Set.Subset.antisymm hCS hSC
      rwa [hEq]
    have h𝒞cnt : 𝒞.Countable := h𝒩cnt.mono h𝒞sub
    have huniv : (Set.univ : Set (WithTopology (Multiplicative ℝ) ⊥)) =
        ⋃ C ∈ 𝒞, Prod.fst '' C := by
      ext r
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
      have hmem : (r, (1 : WithTopology (Equiv.Perm (Fin 2)) ⊤)) ∈ ⋃₀ 𝒞 := by
        rw [hcov]
        exact Set.mem_univ _
      obtain ⟨C, hC, hrc⟩ := Set.mem_sUnion.1 hmem
      exact ⟨C, hC, (r, 1), hrc, rfl⟩
    have hcntUniv : (Set.univ : Set (WithTopology (Multiplicative ℝ) ⊥)).Countable := by
      rw [huniv]
      refine h𝒞cnt.biUnion fun C hC ↦ ?_
      exact (finite_of_isCountablyCompact_discrete ((h𝒞 C hC).2.image continuous_fst)).countable
    exact not_countable_discrete_real hcntUniv
  have hNotOmega : ¬ IsOmegaCellular CounterexampleRealPerm2Group := by
    intro hOm
    let fiber : WithTopology (Multiplicative ℝ) ⊥ → Set CounterexampleRealPerm2Group :=
      fun r ↦ ({r} : Set (WithTopology (Multiplicative ℝ) ⊥)) ×ˢ Set.univ
    let ℱ : Set (Set CounterexampleRealPerm2Group) := Set.range fiber
    have hCell : TopologicalSpace.IsCellularFamily ℱ := by
      rw [TopologicalSpace.isCellularFamily_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨r, rfl⟩
        exact ⟨(isOpen_discrete {r}).prod isOpen_univ,
          ⟨(r, 1), Set.mem_singleton r, Set.mem_univ _⟩⟩
      · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
        refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
        have h1 : x.1 = r₁ := Set.mem_singleton_iff.1 hx₁.1
        have h2 : x.1 = r₂ := Set.mem_singleton_iff.1 hx₂.1
        rw [← h1, h2]
    have hℱcnt : ℱ.Countable := hOm.countable_of_isCellularFamily hCell
    have hinj : Function.Injective fiber := by
      intro r₁ r₂ hEq
      have hmem : (r₁, (1 : WithTopology (Equiv.Perm (Fin 2)) ⊤)) ∈ fiber r₂ := by
        rw [← hEq]
        exact ⟨Set.mem_singleton r₁, Set.mem_univ _⟩
      exact Set.mem_singleton_iff.1 hmem.1
    have hcntUniv : (Set.univ : Set (WithTopology (Multiplicative ℝ) ⊥)).Countable := by
      have hsub : (Set.univ : Set (WithTopology (Multiplicative ℝ) ⊥)) ⊆ fiber ⁻¹' ℱ :=
        fun r _ ↦ Set.mem_range_self r
      exact (hℱcnt.preimage hinj).mono hsub
    exact not_countable_discrete_real hcntUniv
  have hNotUs : ¬ HasPropertyUs CounterexampleRealPerm2Group :=
    fun hUs ↦ hNotOmega (hMalt.isOmegaCellular_of_hasPropertyUs hUs)
  exact ⟨hTG, hSep, hInv, hMul, hApt, hMalt, hReg, hNotT1, hSigma, hExt, hSigma2, hExt2,
    hNoNet, hNotUs, hNotOmega⟩

/-! ### Section 2: Intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness for compact almost paratopological and quasitopological groups: the unit
circle `Circle` is a nontrivial compact regular $T_1$ topological (hence almost paratopological)
group that is $\omega$-cellular. -/
theorem nonvacuity_compact_almostParatopological :
    Nontrivial Circle ∧
    CompactSpace Circle ∧
    T1Space Circle ∧
    RegularSpace Circle ∧
    SeparatelyContinuousMul Circle ∧
    ContinuousInv Circle ∧
    IsAlmostParatopologicalGroup Circle ∧
    IsTopologicalGroup Circle ∧
    IsOmegaCellular Circle := by
  refine ⟨⟨1, -1, (Circle.neg_ne_self (1 : Circle)).symm⟩, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    IsAlmostParatopologicalGroup.of_continuousMul, inferInstance,
    IsOmegaCellular.of_quasitopologicalGroup_sigmaCompactSpace Circle⟩

/-- Non-vacuity witness for non-compact regular $T_1$ $\sigma$-compact topological groups: the
multiplicative unit group `ℝˣ` satisfies every Lindelöf $\Sigma$, closely $\sigma$-countably
compact, $\Sigma$-space, countable-extent, Mal'tsev, $\mathrm{(U_s)}$, and $\omega$-cellularity
hypothesis (on both `ℝˣ` and `ℝˣ × ℝˣ`). -/
theorem nonvacuity_sigma_maltsev_group :
    Nontrivial ℝˣ ∧
    ¬ CompactSpace ℝˣ ∧
    RegularSpace ℝˣ ∧
    T1Space ℝˣ ∧
    SigmaCompactSpace ℝˣ ∧
    IsTopologicalGroup ℝˣ ∧
    TopologicalSpace.IsLindelofSigma ℝˣ ∧
    IsCloselySigmaCountablyCompact ℝˣ ∧
    IsSigmaCountablyCompact ℝˣ ∧
    IsSigmaSpace ℝˣ ∧
    HasCountableExtent ℝˣ ∧
    IsAlmostParatopologicalGroup ℝˣ ∧
    IsSeparatelyContinuousMaltsevOp (groupMaltsevOp ℝˣ) ∧
    HasPropertyUs ℝˣ ∧
    IsOmegaCellular ℝˣ ∧
    IsSigmaSpace (ℝˣ × ℝˣ) ∧
    HasCountableExtent (ℝˣ × ℝˣ) := by
  have hNontriv : Nontrivial ℝˣ := ⟨1, -1, fun h ↦ by
    have hval := congrArg Units.val h
    norm_num at hval⟩
  have hNotComp : ¬ CompactSpace ℝˣ := by
    intro hComp
    have hcompRange : IsCompact (Set.range (Units.val : ℝˣ → ℝ)) :=
      isCompact_range Units.continuous_val
    have hclosedRange : IsClosed (Set.range (Units.val : ℝˣ → ℝ)) := hcompRange.isClosed
    have hrangeEq : Set.range (Units.val : ℝˣ → ℝ) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext r
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩
        exact u.ne_zero
      · intro hr
        exact ⟨Units.mk0 r hr, rfl⟩
    rw [hrangeEq] at hclosedRange
    have hclopen : IsClopen ({(0 : ℝ)} : Set ℝ) :=
      ⟨isClosed_singleton, isClosed_compl_iff.1 hclosedRange⟩
    rcases isClopen_iff.1 hclopen with hE | hUniv
    · have : (0 : ℝ) ∈ (∅ : Set ℝ) := hE ▸ Set.mem_singleton 0
      exact this
    · have : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := hUniv.symm ▸ Set.mem_univ 1
      norm_num at this
  let _ : RegularSpace ℝᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.regularSpace
  let _ : RegularSpace ℝˣ := Units.isInducing_embedProduct.regularSpace
  let _ : SigmaCompactSpace ℝᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let _ : SigmaCompactSpace ℝˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have hLS : TopologicalSpace.IsLindelofSigma ℝˣ :=
    TopologicalSpace.IsLindelofSigma.of_sigmaCompactSpace
  have hCSCC : IsCloselySigmaCountablyCompact ℝˣ := by
    rw [isCloselySigmaCountablyCompact_iff]
    obtain ⟨K, hKc, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := ℝˣ)
    exact ⟨K, fun n ↦ ⟨(hKc n).isClosed, (hKc n).isCountablyCompact⟩, hKcov⟩
  have hSCC : IsSigmaCountablyCompact ℝˣ := hCSCC.isSigmaCountablyCompact
  obtain ⟨hSigma, hExt⟩ :=
    SigmaCompactSpace.isSigmaSpace_and_hasCountableExtent_of_regularSpace ℝˣ
  obtain ⟨hSigma2, hExt2⟩ :=
    SigmaCompactSpace.isSigmaSpace_and_hasCountableExtent_of_regularSpace (ℝˣ × ℝˣ)
  have hApt : IsAlmostParatopologicalGroup ℝˣ :=
    IsAlmostParatopologicalGroup.of_continuousMul
  have hMalt : IsSeparatelyContinuousMaltsevOp (groupMaltsevOp ℝˣ) :=
    isSeparatelyContinuousMaltsevOp_groupMaltsevOp ℝˣ
  have hUs : HasPropertyUs ℝˣ := IsSigmaSpace.hasPropertyUs hSigma hExt
  have hOm : IsOmegaCellular ℝˣ :=
    IsOmegaCellular.of_quasitopologicalGroup_sigmaCompactSpace ℝˣ
  exact ⟨hNontriv, hNotComp, inferInstance, inferInstance, inferInstance, inferInstance,
    hLS, hCSCC, hSCC, hSigma, hExt, hApt, hMalt, hUs, hOm, hSigma2, hExt2⟩

/-- Non-vacuity witness for topology-preserving group homomorphisms: the first projection
`Circle × WithTopology (Equiv.Perm (Fin 2)) ⊤ →* Circle` preserves the topology while failing to be
injective and having a nontrivial kernel. -/
theorem nonvacuity_topologyPreserving_hom :
    IsTopologyPreserving (MonoidHom.fst Circle (WithTopology (Equiv.Perm (Fin 2)) ⊤)) ∧
    ¬ Function.Injective (MonoidHom.fst Circle (WithTopology (Equiv.Perm (Fin 2)) ⊤)) ∧
    Nontrivial (MonoidHom.ker (MonoidHom.fst Circle (WithTopology (Equiv.Perm (Fin 2)) ⊤))) := by
  let _ : IndiscreteTopology (WithTopology (Equiv.Perm (Fin 2)) ⊤) :=
    indiscreteTopology_withTopology_top (Equiv.Perm (Fin 2))
  let φ : (Circle × WithTopology (Equiv.Perm (Fin 2)) ⊤) →* Circle :=
    MonoidHom.fst Circle (WithTopology (Equiv.Perm (Fin 2)) ⊤)
  have hsurj : Function.Surjective φ := fun c ↦ ⟨(c, 1), rfl⟩
  have hq : Topology.IsQuotientMap φ :=
    isOpenMap_fst.isQuotientMap continuous_fst hsurj
  have hfib : ∀ c : Circle, IndiscreteTopology ↥(φ ⁻¹' {c}) := by
    intro c
    refine IndiscreteTopology.of_forall_inseparable fun x y ↦ ?_
    have hxc : x.1.1 = c := x.2
    have hyc : y.1.1 = c := y.2
    have hinsep : Inseparable x.1 y.1 := by
      have h1 : Inseparable x.1.1 y.1.1 := by rw [hxc, hyc]
      have h2 : Inseparable x.1.2 y.1.2 := by
        rw [Inseparable, IndiscreteTopology.nhds_eq, IndiscreteTopology.nhds_eq]
      exact h1.prod h2
    exact (Topology.IsInducing.subtypeVal.inseparable_iff (x := x) (y := y)).1 hinsep
  have h13 := (isTopologyPreserving_tfae hsurj).out 1 3
  have hTP : IsTopologyPreserving φ := h13.2 ⟨hq, hfib⟩
  obtain ⟨a, b, hab⟩ := nontrivial_perm_fin2
  let b₁ : WithTopology (Equiv.Perm (Fin 2)) ⊤ := WithTopology.toTopology ⊤ a
  let b₂ : WithTopology (Equiv.Perm (Fin 2)) ⊤ := WithTopology.toTopology ⊤ b
  have hb : b₁ ≠ b₂ := fun h ↦
    hab ((WithTopology.equiv (X := Equiv.Perm (Fin 2)) (t := ⊤)).symm.injective h)
  have hNotInj : ¬ Function.Injective φ := by
    intro hinj
    have heq : ((1 : Circle), b₁) = ((1 : Circle), b₂) := hinj rfl
    exact hb (congrArg Prod.snd heq)
  have hKerNontriv : Nontrivial (MonoidHom.ker φ) :=
    ⟨⟨(1, b₁), rfl⟩, ⟨(1, b₂), rfl⟩, fun h ↦ hb (congrArg (fun p : MonoidHom.ker φ ↦ p.1.2) h)⟩
  exact ⟨hTP, hNotInj, hKerNontriv⟩

/-! ### Section 3: Basis-generated symmetrized topology counterexample -/

/-- The upper-set subbasis generating the upper-set topology on `Multiplicative ℤ`. -/
def upperIntSubbasis : Set (Set (Multiplicative ℤ)) :=
  {U : Set (Multiplicative ℤ) |
    ∃ k : ℤ, U = {x : Multiplicative ℤ | k ≤ Multiplicative.toAdd x}}

/-- The additive group of integers equipped with the upper-set topology $\tau_{\mathrm{upper}}$,
generated by $\{x \in \mathbb{Z} : k \le x\}$ for $k \in \mathbb{Z}$. -/
abbrev UpperIntGroup :=
  WithTopology (Multiplicative ℤ) (TopologicalSpace.generateFrom upperIntSubbasis)

/-- Group instance on `UpperIntGroup` transported along `WithTopology.equiv`. -/
scoped instance instGroupUpperIntGroup : Group UpperIntGroup :=
  (WithTopology.equiv (X := Multiplicative ℤ)
    (t := TopologicalSpace.generateFrom upperIntSubbasis)).group

private def upperIntMulEquiv : UpperIntGroup ≃* Multiplicative ℤ :=
  (WithTopology.equiv (X := Multiplicative ℤ)
    (t := TopologicalSpace.generateFrom upperIntSubbasis)).mulEquiv

private lemma isOpen_upperInt_ge (k : ℤ) :
    IsOpen {x : UpperIntGroup | k ≤ Multiplicative.toAdd (upperIntMulEquiv x)} := by
  rw [WithTopology.isOpen_iff]
  exact TopologicalSpace.GenerateOpen.basic
    (s := {x : Multiplicative ℤ | k ≤ Multiplicative.toAdd x}) ⟨k, rfl⟩

private lemma upperInt_upward_closed {U : Set UpperIntGroup} (hUo : IsOpen U)
    {x y : UpperIntGroup} (hx : x ∈ U)
    (hle : Multiplicative.toAdd (upperIntMulEquiv x) ≤
      Multiplicative.toAdd (upperIntMulEquiv y)) :
    y ∈ U := by
  have hgen : (TopologicalSpace.generateFrom upperIntSubbasis).IsOpen
      (WithTopology.toTopology (TopologicalSpace.generateFrom upperIntSubbasis) ⁻¹' U) :=
    (WithTopology.isOpen_iff (TopologicalSpace.generateFrom upperIntSubbasis)).1 hUo
  have haux : ∀ W : Set (Multiplicative ℤ),
      (TopologicalSpace.generateFrom upperIntSubbasis).IsOpen W →
      ∀ a b : Multiplicative ℤ, a ∈ W →
      Multiplicative.toAdd a ≤ Multiplicative.toAdd b → b ∈ W := by
    intro W hW
    induction hW with
    | basic s hs =>
      rcases hs with ⟨k, rfl⟩
      exact fun a b ha hab ↦ le_trans ha hab
    | univ =>
      exact fun _ _ _ _ ↦ Set.mem_univ _
    | inter s t _ _ ihs iht =>
      exact fun a b ⟨has, hat⟩ hab ↦ ⟨ihs a b has hab, iht a b hat hab⟩
    | sUnion S _ ih =>
      exact fun a b ⟨s, hsS, has⟩ hab ↦ ⟨s, hsS, ih s hsS a b has hab⟩
  exact haux _ hgen (upperIntMulEquiv x) (upperIntMulEquiv y) hx hle

/-- `UpperIntGroup` is a $T_0$ paratopological (hence almost paratopological) group that is not a
topological group. -/
theorem upperIntGroup_paratopological_t0_not_topological :
    ContinuousMul UpperIntGroup ∧
    T0Space UpperIntGroup ∧
    IsAlmostParatopologicalGroup UpperIntGroup ∧
    ¬ ContinuousInv UpperIntGroup := by
  have hmul : ContinuousMul UpperIntGroup := by
    refine ⟨?_⟩
    rw [continuous_def]
    intro U hUo
    rw [isOpen_prod_iff]
    intro a b hab
    let U₁ : Set UpperIntGroup :=
      {x : UpperIntGroup | Multiplicative.toAdd (upperIntMulEquiv a) ≤
        Multiplicative.toAdd (upperIntMulEquiv x)}
    let U₂ : Set UpperIntGroup :=
      {y : UpperIntGroup | Multiplicative.toAdd (upperIntMulEquiv b) ≤
        Multiplicative.toAdd (upperIntMulEquiv y)}
    refine ⟨U₁, U₂, isOpen_upperInt_ge _, isOpen_upperInt_ge _,
      by dsimp [U₁]; exact le_rfl, by dsimp [U₂]; exact le_rfl, ?_⟩
    rintro ⟨x, y⟩ ⟨hxU₁, hyU₂⟩
    refine upperInt_upward_closed hUo hab ?_
    change Multiplicative.toAdd (upperIntMulEquiv a * upperIntMulEquiv b) ≤
      Multiplicative.toAdd (upperIntMulEquiv x * upperIntMulEquiv y)
    simp only [toAdd_mul]
    exact add_le_add hxU₁ hyU₂
  have ht0 : T0Space UpperIntGroup := by
    refine ⟨fun {x y} hxy ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun heq ↦
      hne (upperIntMulEquiv.injective (Multiplicative.toAdd.injective heq))) with hlt | hlt
    · let Uy : Set UpperIntGroup :=
        {z : UpperIntGroup | Multiplicative.toAdd (upperIntMulEquiv y) ≤
          Multiplicative.toAdd (upperIntMulEquiv z)}
      have hU : IsOpen Uy := isOpen_upperInt_ge _
      have hyU : y ∈ Uy := by dsimp [Uy]; exact le_rfl
      have hxU : x ∈ Uy := (hxy.mem_open_iff hU).2 hyU
      exact (not_le_of_gt hlt) hxU
    · let Ux : Set UpperIntGroup :=
        {z : UpperIntGroup | Multiplicative.toAdd (upperIntMulEquiv x) ≤
          Multiplicative.toAdd (upperIntMulEquiv z)}
      have hU : IsOpen Ux := isOpen_upperInt_ge _
      have hxU : x ∈ Ux := by dsimp [Ux]; exact le_rfl
      have hyU : y ∈ Ux := (hxy.mem_open_iff hU).1 hxU
      exact (not_le_of_gt hlt) hyU
  have hapt : IsAlmostParatopologicalGroup UpperIntGroup :=
    IsAlmostParatopologicalGroup.of_continuousMul
  have hnotInv : ¬ ContinuousInv UpperIntGroup := by
    intro hinv
    let U : Set UpperIntGroup :=
      {z : UpperIntGroup | (0 : ℤ) ≤ Multiplicative.toAdd (upperIntMulEquiv z)}
    have hUo : IsOpen (U⁻¹) := (isOpen_upperInt_ge 0).preimage continuous_inv
    have h0 : (1 : UpperIntGroup) ∈ U⁻¹ := by
      change (0 : ℤ) ≤ Multiplicative.toAdd (upperIntMulEquiv (1 : UpperIntGroup)⁻¹)
      simp
    have h1 : upperIntMulEquiv.symm (Multiplicative.ofAdd (1 : ℤ)) ∈ U⁻¹ :=
      upperInt_upward_closed hUo h0 (by simp)
    change (0 : ℤ) ≤ Multiplicative.toAdd
      (upperIntMulEquiv (upperIntMulEquiv.symm (Multiplicative.ofAdd (1 : ℤ)))⁻¹) at h1
    simp only [map_inv, MulEquiv.apply_symm_apply, toAdd_inv, toAdd_ofAdd,
      Left.nonneg_neg_iff] at h1
    omega
  exact ⟨hmul, ht0, hapt, hnotInv⟩

/-- Counterexample to the literal family in `apt.tex:103` being a topology: on the $T_0$
paratopological group `UpperIntGroup`, $\{0\}$ and $\{2\}$ belong to
$\{U \cap V^{-1} : U, V \in \tau\}$, whereas $\{0\} \cup \{2\}$ does not. -/
theorem symBasis_not_closed_under_union :
    let ℬ : Set (Set UpperIntGroup) :=
      {W : Set UpperIntGroup |
        ∃ U V : Set UpperIntGroup, IsOpen U ∧ IsOpen V ∧ W = U ∩ V⁻¹}
    ∃ W₁ ∈ ℬ, ∃ W₂ ∈ ℬ, W₁ ∪ W₂ ∉ ℬ := by
  intro ℬ
  let e := upperIntMulEquiv
  let p0 : UpperIntGroup := e.symm (Multiplicative.ofAdd 0)
  let p1 : UpperIntGroup := e.symm (Multiplicative.ofAdd 1)
  let p2 : UpperIntGroup := e.symm (Multiplicative.ofAdd 2)
  let W₁ : Set UpperIntGroup := {p0}
  let W₂ : Set UpperIntGroup := {p2}
  refine ⟨W₁, ?_, W₂, ?_, ?_⟩
  · refine ⟨{z | (0 : ℤ) ≤ Multiplicative.toAdd (e z)},
      {z | (0 : ℤ) ≤ Multiplicative.toAdd (e z)},
      isOpen_upperInt_ge 0, isOpen_upperInt_ge 0, ?_⟩
    ext z
    simp only [W₁, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_inv,
      Set.mem_ofPred_eq, map_inv, toAdd_inv]
    constructor
    · rintro rfl
      simp [p0, e]
    · rintro ⟨h0, hle⟩
      apply e.injective
      apply Multiplicative.toAdd.injective
      simp only [p0, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      omega
  · refine ⟨{z | (2 : ℤ) ≤ Multiplicative.toAdd (e z)},
      {z | (-2 : ℤ) ≤ Multiplicative.toAdd (e z)},
      isOpen_upperInt_ge 2, isOpen_upperInt_ge (-2), ?_⟩
    ext z
    simp only [W₂, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_inv,
      Set.mem_ofPred_eq, map_inv, toAdd_inv]
    constructor
    · rintro rfl
      simp [p2, e]
    · rintro ⟨h2, hle⟩
      apply e.injective
      apply Multiplicative.toAdd.injective
      simp only [p2, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      omega
  · rintro ⟨U, V, hUo, hVo, hEq⟩
    have hp0_mem : p0 ∈ W₁ ∪ W₂ := Or.inl rfl
    have hp2_mem : p2 ∈ W₁ ∪ W₂ := Or.inr rfl
    rw [hEq] at hp0_mem hp2_mem
    have hp1U : p1 ∈ U :=
      upperInt_upward_closed hUo hp0_mem.1 (by simp [p0, p1, e])
    have hp1V : p1⁻¹ ∈ V := by
      have hp2V : p2⁻¹ ∈ V := hp2_mem.2
      refine upperInt_upward_closed hVo hp2V ?_
      simp [p1, p2, e]
    have hp1_mem : p1 ∈ U ∩ V⁻¹ := ⟨hp1U, hp1V⟩
    rw [← hEq] at hp1_mem
    rcases hp1_mem with h0 | h2
    · have : (1 : ℤ) = 0 := by
        simpa [p0, p1, e] using congrArg (fun z ↦ Multiplicative.toAdd (e z)) h0
      omega
    · have : (1 : ℤ) = 2 := by
        simpa [p1, p2, e] using congrArg (fun z ↦ Multiplicative.toAdd (e z)) h2
      omega

end Papers.arxiv_2306_06241
