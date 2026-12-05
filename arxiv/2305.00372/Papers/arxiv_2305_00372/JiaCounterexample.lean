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

public import Papers.arxiv_2305_00372.JiaPoset

/-!
# Section 3 (continued): Jia's Counterexample and Resolution of Problem 1.1

Formalizes the non-sobriety and well-filteredness of Jia's dcpo $\Sigma P$ (line 317) and the
main counterexample theorem of Section 3 (lines 318–323) of Qingguo Li and Hualin Miao,
*"The core compactly generated topology"* (`arXiv:2305.00372`), negatively answering both parts of
Escardó–Lawson–Simpson's problem (lines 98–102):

- `not_quasiSober_withScott_jiaPoset`: $\Sigma P$ is not sober.
- `isWellFilteredSpace_withScott_jiaPoset`: $\Sigma P$ is well-filtered.
- `theorem_jia_counterexample`: for Jia's dcpo $P$, its standard sobrification $P^s$ is sober,
  the core compactly generated topology of $P^s$ is not sober, $\Sigma P$ is core compactly
  generated, and $P^s$ is not core compactly generated.
- `problem_escardo_lawson_simpson`: negative resolution of both parts of Problem 1.1.

## Source correspondence

- Problem in Section 1 (`main.tex`, lines 98–102):
  `Papers.arxiv_2305_00372.problem_escardo_lawson_simpson`.
- Non-sobriety and well-filteredness of $\Sigma P$ (`main.tex`,
  lines 163, 317): `Papers.arxiv_2305_00372.not_quasiSober_withScott_jiaPoset`,
  `Papers.arxiv_2305_00372.isWellFilteredSpace_withScott_jiaPoset`.
- Main counterexample theorem of Section 3 (`main.tex`,
  lines 318–323): `Papers.arxiv_2305_00372.theorem_jia_counterexample`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_00372

open Topology TopologicalSpace

public section

section JiaCounterexample

private lemma isIrreducible_univ_withScott_jiaPoset :
    IsIrreducible (Set.univ : Set (WithScott JiaPoset)) := by
  refine ⟨⟨WithScott.toScott ⟨0, 0, 0⟩, trivial⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁U₁⟩ ⟨x₂, _, hx₂U₂⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let F₁ : Set (WithScott JiaPoset) := U₁ᶜ
  let F₂ : Set (WithScott JiaPoset) := U₂ᶜ
  have hF₁ : IsClosed F₁ := hU₁.isClosed_compl
  have hF₂ : IsClosed F₂ := hU₂.isClosed_compl
  have hcov : (Set.univ : Set (WithScott JiaPoset)) ⊆ F₁ ∪ F₂ := by
    intro y _
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hmem : y ∈ Set.univ ∩ (U₁ ∩ U₂) := ⟨trivial, not_not.mp hnot.1, not_not.mp hnot.2⟩
    rw [hemp] at hmem
    exact hmem
  let I := max (WithScott.ofScott x₁).i (WithScott.ofScott x₂).i + 1
  have hpigeon :
      (∀ m : ℕ, ∃ j ≥ m, WithScott.toScott ⟨I, j, ⊤⟩ ∈ F₁) ∨
        (∀ m : ℕ, ∃ j ≥ m, WithScott.toScott ⟨I, j, ⊤⟩ ∈ F₂) := by
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨hno₁, hno₂⟩ := hneither
    push Not at hno₁ hno₂
    obtain ⟨m₁, hm₁⟩ := hno₁
    obtain ⟨m₂, hm₂⟩ := hno₂
    let j₀ := max m₁ m₂
    rcases hcov (Set.mem_univ (WithScott.toScott ⟨I, j₀, ⊤⟩)) with hz₁ | hz₂
    · exact hm₁ j₀ (le_max_left _ _) hz₁
    · exact hm₂ j₀ (le_max_right _ _) hz₂
  rcases hpigeon with hinf₁ | hinf₂
  · have hF₁_props := isClosed_withScott_jiaPoset_iff.mp hF₁
    let x₁₀ := WithScott.ofScott x₁
    have htop : WithScott.toScott ⟨x₁₀.i, x₁₀.j, ⊤⟩ ∈ F₁ :=
      descend_top_of_unbounded hF₁ hinf₁ (Nat.lt_succ_of_le (le_max_left _ _)) x₁₀.j
    have hx₁F₁ : WithScott.toScott x₁₀ ∈ F₁ :=
      hF₁_props.1 (jiaPoset_le_top_in_col x₁₀.i x₁₀.j x₁₀.m) htop
    have hx₁F₁' : x₁ ∈ F₁ := by simpa [x₁₀] using hx₁F₁
    exact hx₁F₁' hx₁U₁
  · have hF₂_props := isClosed_withScott_jiaPoset_iff.mp hF₂
    let x₂₀ := WithScott.ofScott x₂
    have htop : WithScott.toScott ⟨x₂₀.i, x₂₀.j, ⊤⟩ ∈ F₂ :=
      descend_top_of_unbounded hF₂ hinf₂ (Nat.lt_succ_of_le (le_max_right _ _)) x₂₀.j
    have hx₂F₂ : WithScott.toScott x₂₀ ∈ F₂ :=
      hF₂_props.1 (jiaPoset_le_top_in_col x₂₀.i x₂₀.j x₂₀.m) htop
    have hx₂F₂' : x₂ ∈ F₂ := by simpa [x₂₀] using hx₂F₂
    exact hx₂F₂' hx₂U₂

/-- Jia's dcpo $\Sigma P$ is not quasi-sober (and hence not sober). -/
theorem not_quasiSober_withScott_jiaPoset : ¬ QuasiSober (WithScott JiaPoset) := by
  rintro ⟨hsob⟩
  obtain ⟨z, hz⟩ := hsob isIrreducible_univ_withScott_jiaPoset isClosed_univ
  have hz_eq : closure ({z} : Set (WithScott JiaPoset)) = Set.univ := hz.def
  rw [Topology.IsScott.closure_singleton] at hz_eq
  let z₀ := WithScott.ofScott z
  have hmem : WithScott.toScott ⟨z₀.i + 1, 0, ⊤⟩ ∈ Set.Iic z := by
    rw [hz_eq]
    trivial
  have hle : (⟨z₀.i + 1, 0, ⊤⟩ : JiaPoset) ≤ z₀ := hmem
  have hi := jiaPoset_i_le_of_le hle
  change z₀.i + 1 ≤ z₀.i at hi
  omega

/-- Jia's dcpo $\Sigma P$ is a well-filtered space. -/
instance isWellFilteredSpace_withScott_jiaPoset : IsWellFilteredSpace (WithScott JiaPoset) := by
  classical
  rw [isWellFilteredSpace_iff_forall_isKFSet]
  intro A hA
  rcases hirr_jiaPoset (closure A) hA.closure.isIrreducible isClosed_closure with
    ⟨x, hx⟩ | huniv
  · refine ⟨WithScott.toScott x, ?_⟩
    rw [isGenericPoint_def, Topology.IsScott.closure_singleton, hx]
  · exfalso
    obtain ⟨_, ℱ, hℱ, hKcs, hAcl⟩ := hA
    obtain ⟨K₀, hK₀⟩ := hℱ.nonempty
    have hK₀_bdd : ∃ I₀ : ℕ, ∀ x ∈ K₀, (WithScott.ofScott x).i ≤ I₀ := by
      by_contra hnotbdd
      push Not at hnotbdd
      let g : ℕ → WithScott JiaPoset := Nat.rec
        (Classical.choose (hnotbdd 0))
        fun _ prev ↦ Classical.choose (hnotbdd ((WithScott.ofScott prev).i + 1))
      have hg_mem : ∀ n, g n ∈ K₀ := by
        intro n
        cases n with
        | zero => exact (Classical.choose_spec (hnotbdd 0)).1
        | succ n =>
          exact (Classical.choose_spec (hnotbdd ((WithScott.ofScott (g n)).i + 1))).1
      let g₀ : ℕ → JiaPoset := fun n ↦ WithScott.ofScott (g n)
      have hg_step : ∀ n : ℕ, (g₀ n).i + 2 ≤ (g₀ (n + 1)).i := by
        intro n
        have hlt : (g₀ n).i + 1 < (g₀ (n + 1)).i :=
          (Classical.choose_spec (hnotbdd ((WithScott.ofScott (g n)).i + 1))).2
        omega
      have hg_add : ∀ m d : ℕ, (g₀ m).i + 2 * d ≤ (g₀ (m + d)).i := by
        intro m d
        induction d with
        | zero => simp
        | succ d ih =>
          have hst := hg_step (m + d)
          change (g₀ (m + d)).i + 2 ≤ (g₀ (m + (d + 1))).i at hst
          omega
      have hg_two_mul : ∀ n : ℕ, 2 * n ≤ (g₀ n).i := by
        intro n
        have h0 := hg_add 0 n
        simp only [zero_add] at h0
        omega
      let F : ℕ → Set (WithScott JiaPoset) := fun k ↦
        {w | ∃ n ≥ k, WithScott.ofScott w ≤ g₀ n}
      have hF_closed : ∀ k : ℕ, IsClosed (F k) := by
        intro k
        rw [isClosed_withScott_jiaPoset_iff]
        refine ⟨?_, ?_⟩
        · rintro x y hyx ⟨n, hnk, hxg⟩
          simp only [F, Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott] at hxg ⊢
          exact ⟨n, hnk, hyx.trans hxg⟩
        · intro D hDsub hDne hDdir u hDu
          rcases jiaPoset_directed_isLUB_dichotomy hDdir hDne hDu with huD | ⟨hall_ij, _, _⟩
          · exact hDsub huD
          · obtain ⟨d₀, hd₀⟩ := hDne
            obtain ⟨n₀, hn₀k, hd₀g⟩ : ∃ n₀ ≥ k, d₀ ≤ g₀ n₀ := by
              simpa [F] using hDsub hd₀
            have hall_le : ∀ d ∈ D, d ≤ g₀ n₀ := by
              intro d hd
              obtain ⟨n, _, hdg⟩ : ∃ n ≥ k, d ≤ g₀ n := by
                simpa [F] using hDsub hd
              have hn_eq : n = n₀ := by
                have h1 := jiaPoset_i_le_of_le hd₀g
                have h2 := jiaPoset_i_le_succ_of_le hd₀g
                have h3 := jiaPoset_i_le_of_le hdg
                have h4 := jiaPoset_i_le_succ_of_le hdg
                have hd₀i := (hall_ij d₀ hd₀).1
                have hdi := (hall_ij d hd).1
                rcases lt_trichotomy n n₀ with hlt | rfl | hgt
                · have hgap := hg_add n (n₀ - n)
                  have heq : n + (n₀ - n) = n₀ := by omega
                  rw [heq] at hgap
                  omega
                · rfl
                · have hgap := hg_add n₀ (n - n₀)
                  have heq : n₀ + (n - n₀) = n := by omega
                  rw [heq] at hgap
                  omega
              exact hn_eq ▸ hdg
            simp only [F, Set.mem_preimage, Set.mem_ofPred_eq, WithScott.ofScott_toScott]
            exact ⟨n₀, hn₀k, hDu.2 hall_le⟩
      have hF_inter : (⋂ k : ℕ, F k) = ∅ := by
        ext w
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hall
        obtain ⟨n, hnk, hwg⟩ := hall ((WithScott.ofScott w).i + 1)
        have h1 := jiaPoset_i_le_succ_of_le hwg
        have h2 := hg_two_mul n
        omega
      have hcov_K₀ : K₀ ⊆ ⋃ k : ℕ, (F k)ᶜ := by
        intro x _
        have hnot : x ∉ ⋂ k : ℕ, F k := by
          rw [hF_inter]
          exact Set.notMem_empty x
        rw [Set.mem_iInter, not_forall] at hnot
        obtain ⟨k, hk⟩ := hnot
        exact Set.mem_iUnion.mpr ⟨k, hk⟩
      obtain ⟨t, ht⟩ := (hKcs K₀ hK₀).isCompact.elim_finite_subcover
        (fun k ↦ (F k)ᶜ) (fun k ↦ (hF_closed k).isOpen_compl) hcov_K₀
      let k₀ := t.sup id
      obtain ⟨k, hkt, hgk₀_not⟩ := Set.mem_iUnion₂.mp (ht (hg_mem k₀))
      exact hgk₀_not ⟨k₀, Finset.le_sup (f := id) hkt, le_rfl⟩
    obtain ⟨I₀, hI₀⟩ := hK₀_bdd
    let B : Set (WithScott JiaPoset) := {x | (WithScott.ofScott x).i ≤ I₀}
    have hB_hit : B ∈ hitCloseds ℱ := by
      refine ⟨isClosed_level_le I₀, fun K hK ↦ ?_⟩
      obtain ⟨K', hK'ℱ, hK'K₀, hK'K⟩ := hℱ.directedOn K₀ hK₀ K hK
      have hAcl' : closure A ∈ minimalHitCloseds ℱ := hAcl
      rw [huniv] at hAcl'
      obtain ⟨x, _, hxK'⟩ := hAcl'.prop.2 K' hK'ℱ
      exact ⟨x, hI₀ x (hK'K₀ hxK'), hK'K hxK'⟩
    have hAcl' : closure A ∈ minimalHitCloseds ℱ := hAcl
    rw [huniv] at hAcl'
    have hBeq : B = Set.univ := hAcl'.eq_of_subset hB_hit (Set.subset_univ _)
    have hmem : WithScott.toScott ⟨I₀ + 1, 0, ⊤⟩ ∈ B := hBeq ▸ Set.mem_univ _
    change I₀ + 1 ≤ I₀ at hmem
    omega

/-- For Jia's well-filtered non-sober dcpo $P$, its standard sobrification $P^s$ is sober ($T_0$
and quasi-sober), the core compactly generated topology of $P^s$ is not sober (not even
quasi-sober), $\Sigma P$ is core compactly generated, and $P^s$ is not core compactly
generated. -/
theorem theorem_jia_counterexample :
    let Ps := StandardSobrification (WithScott JiaPoset)
    (T0Space Ps ∧ QuasiSober Ps) ∧
      ¬ @QuasiSober Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) ∧
      CoreCompactlyGeneratedSpace (WithScott JiaPoset) ∧
      ¬ CoreCompactlyGeneratedSpace Ps := by
  dsimp only
  let Ps := StandardSobrification (WithScott JiaPoset)
  have hPs_sober : QuasiSober Ps := by
    rw [← SubsetSelection.isHSober_irreducible_iff_quasiSober]
    exact SubsetSelection.isHSober_completion SubsetSelection.irreducible.{0}
      SubsetSelection.isIrreducible_irreducible (WithScott JiaPoset)
  have hwithScott_ccg : CoreCompactlyGeneratedSpace (WithScott JiaPoset) :=
    coreCompactlyGeneratedSpace_iff_isOpen.mpr
      (uCoreCompactlyGeneratedSpace_iff_isOpen.mp inferInstance)
  have hccg_not_sober : ¬ @QuasiSober Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) := by
    intro hsob_ccg
    have hcore := proposition_core not_quasiSober_withScott_jiaPoset hirr_jiaPoset
    let topPs : Ps :=
      ⟨Set.univ, isClosed_univ,
        SubsetSelection.IsHDetermined.of_mem_sets
          ((SubsetSelection.mem_irreducible_sets_iff).mpr isIrreducible_univ_withScott_jiaPoset)⟩
    have hspec_iff : ∀ A B : Ps, A ⤳ B ↔ B.carrier ⊆ A.carrier := by
      intro A B
      rw [specializes_iff_mem_closure, SubsetSelection.Completion.closure_singleton_eq_subset]
      rfl
    let η : WithScott JiaPoset → Ps := standardSobrificationUnit (WithScott JiaPoset)
    have hη_carrier : ∀ x : WithScott JiaPoset, (η x).carrier = Set.Iic x := by
      intro x
      change (standardSobrificationUnit (WithScott JiaPoset) x).carrier = Set.Iic x
      rw [standardSobrificationUnit_carrier, Topology.IsScott.closure_singleton]
    have hη_ne_top : ∀ x : WithScott JiaPoset, η x ≠ topPs := by
      intro x hx
      apply not_quasiSober_withScott_jiaPoset
      refine ⟨fun {A} hA hAcl ↦ ?_⟩
      rcases hirr_jiaPoset A hA hAcl with ⟨y, rfl⟩ | rfl
      · exact ⟨WithScott.toScott y, Topology.IsScott.closure_singleton⟩
      · refine ⟨x, ?_⟩
        change closure ({x} : Set (WithScott JiaPoset)) = Set.univ
        rw [Topology.IsScott.closure_singleton, ← hη_carrier x, hx]
    have hη_surj_compl : ∀ A : Ps, A ≠ topPs → ∃ x : WithScott JiaPoset, η x = A := by
      intro A hA
      have hAirr : IsIrreducible A.carrier :=
        (SubsetSelection.mem_irreducible_sets_iff).mp
          (SubsetSelection.IsHDetermined.isIrreducible SubsetSelection.isIrreducible_irreducible
            A.isHDetermined)
      rcases hirr_jiaPoset A.carrier hAirr A.isClosed with ⟨x, hx⟩ | huniv
      · refine ⟨WithScott.toScott x, ?_⟩
        ext : 1
        rw [hη_carrier, hx]
      · exfalso
        apply hA
        ext : 1
        exact huniv
    have htop_open_ccg :
        @IsOpen Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) ({topPs} : Set Ps) := by
      rw [hcore]
      let : TopologicalSpace (Specialization Ps) := Topology.scott (Specialization Ps) Set.univ
      have : Topology.IsScott (Specialization Ps) Set.univ := ⟨rfl⟩
      rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
      refine ⟨?_, ?_⟩
      · intro A B hAB hAtop
        have hAeq : Specialization.ofEquiv A = topPs := hAtop
        have hBtop : Specialization.ofEquiv B ⤳ topPs := hAeq ▸ hAB
        have huniv_sub : Set.univ ⊆ (Specialization.ofEquiv B).carrier :=
          (hspec_iff (Specialization.ofEquiv B) topPs).mp hBtop
        change Specialization.ofEquiv B = topPs
        ext : 1
        exact Set.Subset.antisymm (Set.subset_univ _) huniv_sub
      · intro 𝒟 _ h𝒟ne h𝒟dir B h𝒟lub hBtop
        have hBeq : Specialization.ofEquiv B = topPs := hBtop
        by_contra hall
        rw [Set.not_nonempty_iff_eq_empty] at hall
        have hD_ne_top : ∀ D ∈ 𝒟, Specialization.ofEquiv D ≠ topPs := by
          intro D hD hDtop
          have hmem : D ∈ 𝒟 ∩ Specialization.ofEquiv ⁻¹' {topPs} := ⟨hD, hDtop⟩
          rw [hall] at hmem
          exact hmem
        have hex_elt : ∀ D ∈ 𝒟, ∃ x : JiaPoset,
            (Specialization.ofEquiv D).carrier = Set.Iic (WithScott.toScott x) := by
          intro D hD
          obtain ⟨x, hx⟩ := hη_surj_compl (Specialization.ofEquiv D) (hD_ne_top D hD)
          refine ⟨WithScott.ofScott x, ?_⟩
          rw [← hx, hη_carrier, WithScott.toScott_ofScott]
        let S : Set JiaPoset := {x : JiaPoset | ∃ D ∈ 𝒟,
          (Specialization.ofEquiv D).carrier = Set.Iic (WithScott.toScott x)}
        have hSne : S.Nonempty := by
          obtain ⟨D₀, hD₀⟩ := h𝒟ne
          obtain ⟨x₀, hx₀⟩ := hex_elt D₀ hD₀
          exact ⟨x₀, D₀, hD₀, hx₀⟩
        have hSdir : DirectedOn (· ≤ ·) S := by
          rintro x₁ ⟨D₁, hD₁, h1⟩ x₂ ⟨D₂, hD₂, h2⟩
          obtain ⟨D₃, hD₃, h13, h23⟩ := h𝒟dir D₁ hD₁ D₂ hD₂
          obtain ⟨x₃, h3⟩ := hex_elt D₃ hD₃
          refine ⟨x₃, ⟨D₃, hD₃, h3⟩, ?_, ?_⟩
          · have hsub : Set.Iic (WithScott.toScott x₁) ⊆ Set.Iic (WithScott.toScott x₃) := by
              rw [← h1, ← h3]; exact (hspec_iff _ _).mp h13
            exact hsub (Set.mem_Iic.mpr le_rfl)
          · have hsub : Set.Iic (WithScott.toScott x₂) ⊆ Set.Iic (WithScott.toScott x₃) := by
              rw [← h2, ← h3]; exact (hspec_iff _ _).mp h23
            exact hsub (Set.mem_Iic.mpr le_rfl)
        obtain ⟨u, hu⟩ := jiaPoset_directed_has_sup S hSdir hSne
        let uPs : Ps := η (WithScott.toScott u)
        have hBub : B ≤ Specialization.toEquiv uPs := by
          apply h𝒟lub.2
          intro D hD
          change uPs ⤳ Specialization.ofEquiv D
          rw [hspec_iff]
          dsimp only [uPs]
          rw [hη_carrier]
          obtain ⟨x, hx⟩ := hex_elt D hD
          rw [hx]
          exact Set.Iic_subset_Iic.mpr (hu.1 ⟨D, hD, hx⟩)
        have hsub : (Specialization.ofEquiv B).carrier ⊆ uPs.carrier :=
          (hspec_iff uPs (Specialization.ofEquiv B)).mp hBub
        rw [hBeq] at hsub
        dsimp only [uPs] at hsub
        rw [hη_carrier] at hsub
        have hmem : WithScott.toScott ⟨u.i + 1, 0, ⊤⟩ ∈ Set.Iic (WithScott.toScott u) :=
          hsub (Set.mem_univ _)
        have hle : (⟨u.i + 1, 0, ⊤⟩ : JiaPoset) ≤ u := hmem
        have hi := jiaPoset_i_le_of_le hle
        change u.i + 1 ≤ u.i at hi
        omega
    let F : Set Ps := ({topPs} : Set Ps)ᶜ
    have hF_closed : @IsClosed Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) F :=
      @IsOpen.isClosed_compl Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) _ htop_open_ccg
    have hη_cont : Continuous η := by
      dsimp only [η]
      rw [standardSobrificationUnit_def]
      exact SubsetSelection.Completion.continuous_unit SubsetSelection.irreducible.{0}
    have hη_cont_ccg :
        @Continuous (WithScott JiaPoset) Ps _ (TopologicalSpace.coreCompactlyGenerated.{0} Ps) η :=
      by
        refine @continuous_from_uCoreCompactlyGeneratedSpace.{0} (WithScott JiaPoset) Ps _
          (TopologicalSpace.coreCompactlyGenerated.{0} Ps) _ η fun C g ↦ ?_
        rw [continuous_def]
        intro U hU
        exact (isOpen_coreCompactlyGenerated_iff.mp hU) C.carrier (η ∘ g)
          (hη_cont.comp g.continuous)
    have hF_irr : @IsIrreducible Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) F := by
      refine ⟨⟨η (WithScott.toScott ⟨0, 0, 0⟩), hη_ne_top _⟩, ?_⟩
      intro U₁ U₂ hU₁ hU₂ ⟨A₁, hA₁F, hA₁U₁⟩ ⟨A₂, hA₂F, hA₂U₂⟩
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      let G₁ : Set Ps := U₁ᶜ
      let G₂ : Set Ps := U₂ᶜ
      have hG₁ : @IsClosed Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) G₁ :=
        @IsOpen.isClosed_compl Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) _ hU₁
      have hG₂ : @IsClosed Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) G₂ :=
        @IsOpen.isClosed_compl Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) _ hU₂
      have hcov : F ⊆ G₁ ∪ G₂ := by
        intro A hAF
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hmem : A ∈ F ∩ (U₁ ∩ U₂) := ⟨hAF, not_not.mp hnot.1, not_not.mp hnot.2⟩
        rw [hemp] at hmem
        exact hmem
      have hG₁_pre : IsClosed (η ⁻¹' G₁) :=
        @IsClosed.preimage _ _ _ (TopologicalSpace.coreCompactlyGenerated.{0} Ps) η hη_cont_ccg G₁
          hG₁
      have hG₂_pre : IsClosed (η ⁻¹' G₂) :=
        @IsClosed.preimage _ _ _ (TopologicalSpace.coreCompactlyGenerated.{0} Ps) η hη_cont_ccg G₂
          hG₂
      have hcov_pre : (Set.univ : Set (WithScott JiaPoset)) ⊆ η ⁻¹' G₁ ∪ η ⁻¹' G₂ := by
        intro x _
        exact hcov (hη_ne_top x)
      obtain ⟨x₁, rfl⟩ := hη_surj_compl A₁ hA₁F
      obtain ⟨x₂, rfl⟩ := hη_surj_compl A₂ hA₂F
      obtain ⟨y, _, hy₁, hy₂⟩ := isIrreducible_univ_withScott_jiaPoset.isPreirreducible
        (η ⁻¹' G₁)ᶜ (η ⁻¹' G₂)ᶜ hG₁_pre.isOpen_compl hG₂_pre.isOpen_compl
        ⟨x₁, Set.mem_univ x₁, fun hx₁G ↦ hx₁G hA₁U₁⟩
        ⟨x₂, Set.mem_univ x₂, fun hx₂G ↦ hx₂G hA₂U₂⟩
      rcases hcov_pre (Set.mem_univ y) with hyG₁ | hyG₂
      · exact hy₁ hyG₁
      · exact hy₂ hyG₂
    rcases hsob_ccg with ⟨hsob_ccg⟩
    obtain ⟨A₀, hA₀⟩ := hsob_ccg hF_irr hF_closed
    have hA₀_mem : A₀ ∈ F :=
      @IsGenericPoint.mem Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) A₀ F hA₀
    obtain ⟨x₀, rfl⟩ := hη_surj_compl A₀ hA₀_mem
    let x₁ : WithScott JiaPoset := WithScott.toScott ⟨(WithScott.ofScott x₀).i + 1, 0, ⊤⟩
    have hx₁_mem : η x₁ ∈ F := hη_ne_top x₁
    have hspec_ccg :
        @Specializes Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) (η x₀) (η x₁) := by
      rw [@specializes_iff_mem_closure Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps),
        @IsGenericPoint.def Ps (TopologicalSpace.coreCompactlyGenerated.{0} Ps) _ _ hA₀]
      exact hx₁_mem
    have hspec : η x₀ ⤳ η x₁ := specializes_coreCompactlyGenerated_iff.mp hspec_ccg
    have hsub : (η x₁).carrier ⊆ (η x₀).carrier := (hspec_iff (η x₀) (η x₁)).mp hspec
    rw [hη_carrier, hη_carrier] at hsub
    have hle_ws : x₁ ≤ x₀ := hsub (Set.mem_Iic.mpr le_rfl)
    have hle : (⟨(WithScott.ofScott x₀).i + 1, 0, ⊤⟩ : JiaPoset) ≤ WithScott.ofScott x₀ := hle_ws
    have hi := jiaPoset_i_le_of_le hle
    change (WithScott.ofScott x₀).i + 1 ≤ (WithScott.ofScott x₀).i at hi
    omega
  have hPs_not_ccg : ¬ CoreCompactlyGeneratedSpace Ps := by
    intro hccg
    apply hccg_not_sober
    have heq : (inferInstance : TopologicalSpace Ps) =
        TopologicalSpace.coreCompactlyGenerated.{0} Ps :=
      @eq_coreCompactlyGenerated.{0, 0} Ps _ hccg
    rw [← heq]
    exact hPs_sober
  exact ⟨⟨inferInstance, hPs_sober⟩, hccg_not_sober, hwithScott_ccg, hPs_not_ccg⟩

/-- Negative resolution of Escardó–Lawson–Simpson's problem: there exists a sober ($T_0$
quasi-sober) space whose core compactly generated topology is not sober, and dually there exists
a core compactly generated $T_0$ space whose standard sobrification is not core compactly
generated. -/
theorem problem_escardo_lawson_simpson :
    (∃ (X : Type) (tX : TopologicalSpace X),
      @T0Space X tX ∧ @QuasiSober X tX ∧
        ¬ (@T0Space X (@TopologicalSpace.coreCompactlyGenerated.{0} X tX) ∧
          @QuasiSober X (@TopologicalSpace.coreCompactlyGenerated.{0} X tX))) ∧
      (∃ (Y : Type) (tY : TopologicalSpace Y) (hT0 : @T0Space Y tY),
        @CoreCompactlyGeneratedSpace Y tY ∧
          ¬ @CoreCompactlyGeneratedSpace (@StandardSobrification Y tY hT0) inferInstance) := by
  obtain ⟨⟨hPs_t0, hPs_sober⟩, hccg_not_sober, hY_ccg, hPs_not_ccg⟩ := theorem_jia_counterexample
  refine ⟨⟨StandardSobrification (WithScott JiaPoset), inferInstance, hPs_t0, hPs_sober,
    fun h ↦ hccg_not_sober h.2⟩,
    ⟨WithScott JiaPoset, inferInstance, inferInstance, hY_ccg, hPs_not_ccg⟩⟩

end JiaCounterexample

end

end Papers.arxiv_2305_00372
