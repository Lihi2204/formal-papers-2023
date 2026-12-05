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

/-!
# Section 6: The Product of Two Core Compactly Generated Spaces

Formalizes Section 6 of Qingguo Li and Hualin Miao, *"The core compactly generated topology"*
(`arXiv:2305.00372`):

- `theorem_core_compact_iff_prod_core_compactly_generated`: for any core compactly generated
  space $X$, $X$ is core compact if and only if for every core compactly generated space $Y$,
  $\mathcal{O}(X \times Y) = \mathcal{C}(X \times Y)$ (i.e., $X \times Y$ is core compactly
  generated).
- `not_coreCompactlyGeneratedSpace_prod_rat_opens`: concrete separating instance witnessing that
  $\mathbb{Q} \times \Sigma\mathcal{O}(\mathbb{Q})$ is not core compactly generated despite both
  factors being core compactly generated.

## Source correspondence

- Main theorem of Section 6 (`main.tex`, lines 472–500):
  `Papers.arxiv_2305_00372.theorem_core_compact_iff_prod_core_compactly_generated`.
- Proper containment remark (`main.tex`, line 470, citing
  Escardó–Lawson–Simpson Example 5.1):
  `Papers.arxiv_2305_00372.not_coreCompactlyGeneratedSpace_prod_rat_opens`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_00372

open PaperLib Topology TopologicalSpace

public section

section ProductCoreCompactGenerated

universe u

private noncomputable def wayBelowInterp {C : Type u} [TopologicalSpace C] [CoreCompactSpace C]
    (V W : Opens C) : Opens C :=
  by
    classical
    exact if h : Order.WayBelow V W then (Order.WayBelow.exists_between h).choose else W

private lemma wayBelowInterp_spec {C : Type u} [TopologicalSpace C] [CoreCompactSpace C]
    {V W : Opens C} (h : Order.WayBelow V W) :
    Order.WayBelow V (wayBelowInterp V W) ∧ Order.WayBelow (wayBelowInterp V W) W := by
  classical
  dsimp only [wayBelowInterp]
  split_ifs
  exact (Order.WayBelow.exists_between h).choose_spec

private lemma coreCompactSpace_of_prod_withScott_opens {X : Type u} [TopologicalSpace X]
    (hprod : CoreCompactlyGeneratedSpace (X × WithScott (Opens X))) :
    CoreCompactSpace X := by
  let Y := WithScott (Opens X)
  rw [coreCompactSpace_iff_isOpen_eval_withScott_opens]
  let G : Set (X × Y) := {p | p.1 ∈ ((WithScott.ofScott p.2 : Opens X) : Set X)}
  change IsOpen G
  rw [coreCompactlyGeneratedSpace_iff_isOpen] at hprod
  apply hprod
  intro C ρ
  let p₁ : C.carrier → X := Prod.fst ∘ ρ
  let p₂ : C.carrier → Y := Prod.snd ∘ ρ
  have hp₁ : Continuous p₁ := continuous_fst.comp ρ.continuous
  have hp₂ : Continuous p₂ := continuous_snd.comp ρ.continuous
  rw [isOpen_iff_mem_nhds]
  intro c hc
  have hxc_mem : p₁ c ∈ ((WithScott.ofScott (p₂ c) : Opens X) : Set X) := hc
  let V₁ : Opens C.carrier :=
    ⟨p₁ ⁻¹' ((WithScott.ofScott (p₂ c) : Opens X) : Set X),
      (WithScott.ofScott (p₂ c) : Opens X).isOpen.preimage hp₁⟩
  obtain ⟨V, hcV, hVV₁⟩ := CoreCompactSpace.exists_wayBelow_mem (U := V₁) hxc_mem
  let W : ℕ → Opens C.carrier := fun n ↦ (wayBelowInterp V)^[n] V₁
  have hW_props : ∀ n : ℕ, Order.WayBelow V (W n) ∧ Order.WayBelow (W (n + 1)) (W n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hVV₁, ?_⟩
      dsimp only [W, Function.iterate_zero, Function.iterate_one, id_eq]
      exact (wayBelowInterp_spec hVV₁).2
    | succ n ih =>
      have hWn1 : Order.WayBelow V (W (n + 1)) := ih.1 |> fun hWn ↦ by
        dsimp only [W] at hWn ⊢
        rw [Function.iterate_succ_apply']
        exact (wayBelowInterp_spec hWn).1
      refine ⟨hWn1, ?_⟩
      dsimp only [W] at hWn1 ⊢
      rw [Function.iterate_succ_apply' (wayBelowInterp V) (n + 1)]
      exact (wayBelowInterp_spec hWn1).2
  let A : ℕ → Set (Opens X) := fun n ↦ {U : Opens X | p₁ '' (W n : Set C.carrier) ⊆ (U : Set X)}
  let R : Set (Opens X) := ⋃ n : ℕ, A n
  have hR_open : IsOpen (WithScott.ofScott ⁻¹' R : Set Y) := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
    refine ⟨?_, ?_⟩
    · intro U₁ U₂ hU₁₂ hU₁R
      obtain ⟨n, hU₁An⟩ := Set.mem_iUnion.mp hU₁R
      have hsub :
          ((WithScott.ofScott U₁ : Opens X) : Set X) ⊆
            ((WithScott.ofScott U₂ : Opens X) : Set X) := hU₁₂
      exact Set.mem_iUnion.mpr ⟨n, hU₁An.trans hsub⟩
    · intro 𝒟 _ h𝒟ne h𝒟dir s h𝒟lub hsR
      obtain ⟨n, hAn⟩ := Set.mem_iUnion.mp hsR
      let 𝒟_C : Set (Opens C.carrier) :=
        (fun y : Y ↦
          (⟨p₁ ⁻¹' ((WithScott.ofScott y : Opens X) : Set X),
            (WithScott.ofScott y).isOpen.preimage hp₁⟩ : Opens C.carrier)) '' 𝒟
      have h𝒟C_ne : 𝒟_C.Nonempty := h𝒟ne.image _
      have h𝒟C_dir : DirectedOn (· ≤ ·) 𝒟_C := by
        rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
        obtain ⟨y₃, hy₃, h₁₃, h₂₃⟩ := h𝒟dir y₁ hy₁ y₂ hy₂
        have hs₁₃ :
            ((WithScott.ofScott y₁ : Opens X) : Set X) ⊆
              ((WithScott.ofScott y₃ : Opens X) : Set X) := h₁₃
        have hs₂₃ :
            ((WithScott.ofScott y₂ : Opens X) : Set X) ⊆
              ((WithScott.ofScott y₃ : Opens X) : Set X) := h₂₃
        exact ⟨_, ⟨y₃, hy₃, rfl⟩, Set.preimage_mono hs₁₃, Set.preimage_mono hs₂₃⟩
      have hs_eq : WithScott.ofScott s = sSup (WithScott.ofScott '' 𝒟) := by
        have hlub_O : IsLUB (WithScott.ofScott '' 𝒟) (WithScott.ofScott s) :=
          ⟨fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ h𝒟lub.1 hy,
            fun b hb ↦ h𝒟lub.2 fun y hy ↦ hb (Set.mem_image_of_mem WithScott.ofScott hy)⟩
        exact hlub_O.sSup_eq.symm
      have hWn_le : W n ≤ sSup 𝒟_C := by
        intro a haWn
        have hmem : p₁ a ∈ ((WithScott.ofScott s : Opens X) : Set X) :=
          hAn (Set.mem_image_of_mem p₁ haWn)
        rw [hs_eq] at hmem
        obtain ⟨_, ⟨y, hy𝒟, rfl⟩, hay⟩ := Opens.mem_sSup.mp hmem
        exact Opens.mem_sSup.mpr ⟨⟨p₁ ⁻¹' ((WithScott.ofScott y : Opens X) : Set X),
          (WithScott.ofScott y).isOpen.preimage hp₁⟩, ⟨y, hy𝒟, rfl⟩, hay⟩
      obtain ⟨_, ⟨y, hy𝒟, rfl⟩, hWn1y⟩ :=
        (Order.wayBelow_iff_sSup.mp (hW_props n).2) h𝒟C_ne h𝒟C_dir hWn_le
      refine ⟨y, hy𝒟, Set.mem_iUnion.mpr ⟨n + 1, ?_⟩⟩
      rintro _ ⟨a, haWn1, rfl⟩
      exact hWn1y haWn1
  let W_open : Set C.carrier := p₂ ⁻¹' (WithScott.ofScott ⁻¹' R)
  have hW_open : IsOpen W_open := hR_open.preimage hp₂
  have hc_W_open : c ∈ W_open := by
    refine Set.mem_iUnion.mpr ⟨0, ?_⟩
    rintro _ ⟨a, haV₁, rfl⟩
    exact haV₁
  refine Filter.mem_of_superset (Filter.inter_mem (hW_open.mem_nhds hc_W_open)
    (V.isOpen.mem_nhds hcV)) ?_
  intro a ⟨haW, haV⟩
  obtain ⟨n, haAn⟩ := Set.mem_iUnion.mp haW
  have haWn : a ∈ (W n : Set C.carrier) := (hW_props n).1.le haV
  exact haAn (Set.mem_image_of_mem p₁ haWn)

/-- Let $X$ be a core compactly generated topological space. Then $X$ is core compact if and only
if for every core compactly generated space $Y$ in the same universe, the Tychonoff product
$X \times Y$ is core compactly generated ($\mathcal{O}(X \times Y) = \mathcal{C}(X \times Y)$). -/
theorem theorem_core_compact_iff_prod_core_compactly_generated {X : Type u} [TopologicalSpace X]
    [CoreCompactlyGeneratedSpace X] :
    CoreCompactSpace X ↔
      ∀ (Y : Type u) [TopologicalSpace Y],
        CoreCompactlyGeneratedSpace Y → CoreCompactlyGeneratedSpace (X × Y) := by
  constructor
  · intro _ Y _ hY
    have : UCoreCompactlyGeneratedSpace.{u} Y :=
      (uCoreCompactlyGeneratedSpace_iff_isOpen).mpr
        ((coreCompactlyGeneratedSpace_iff_isOpen).mp hY)
    have hprod : UCoreCompactlyGeneratedSpace.{u} (X × Y) :=
      uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_left
    exact (coreCompactlyGeneratedSpace_iff_isOpen).mpr
      ((uCoreCompactlyGeneratedSpace_iff_isOpen).mp hprod)
  · intro hall
    have hY_ccg : CoreCompactlyGeneratedSpace (WithScott (Opens X)) :=
      coreCompactlyGeneratedSpace_iff_isOpen.mpr
        (uCoreCompactlyGeneratedSpace_iff_isOpen.mp inferInstance)
    exact coreCompactSpace_of_prod_withScott_opens (hall (WithScott (Opens X)) hY_ccg)

/-- Concrete non-vacuity and separating witness: both $\mathbb{Q}$ and
$\Sigma\mathcal{O}(\mathbb{Q})$ are core compactly generated, yet their topological product
$\mathbb{Q} \times \Sigma\mathcal{O}(\mathbb{Q})$ is not core compactly generated. -/
theorem not_coreCompactlyGeneratedSpace_prod_rat_opens :
    CoreCompactlyGeneratedSpace ℚ ∧
      CoreCompactlyGeneratedSpace (WithScott (Opens ℚ)) ∧
      ¬ CoreCompactlyGeneratedSpace (ℚ × WithScott (Opens ℚ)) :=
  ⟨inferInstance, inferInstance,
    fun hprod ↦ Rat.not_coreCompactSpace (coreCompactSpace_of_prod_withScott_opens hprod)⟩

end ProductCoreCompactGenerated

end

end Papers.arxiv_2305_00372
