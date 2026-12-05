module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.Model
public import PaperLib.Probability.StatisticalMechanics.QuasilocalSpecification

/-!
# Second-Layer Cylinder Events and Positivity

Tree-ball helper lemmas and second-layer cylinder events (`twoBallEvent`, `zeroOneShellEvent`,
`zeroBandEvent`), together with measurability and strict positivity under the second-layer
measure `secondLayerMeasure` under standard Lean axioms.

## Main declarations

- `vertexLength_adj_le`, `exists_child_of_not_ballFinset_ge_one`, `neighbor_ballFinset_succ`,
  `removeIsolated_ball2_eq_of_eq`: tree-ball distance and non-isolation helper lemmas.
- `twoBallEvent`, `zeroOneShellEvent`, `zeroBandEvent`: second-layer cylinder events on `B_2(ρ)`,
  annular shells `B_r \ B_2` / `B_s \ B_r`, and zero bands `B_{2R} \ B_2`.
- `measurableSet_cylinderEventsOn_twoBallEvent`, `measurableSet_twoBallEvent`,
  `measurableSet_cylinderEventsOn_compl_zeroOneShellEvent`, `measurableSet_zeroOneShellEvent`,
  `measurableSet_cylinderEventsOn_compl_zeroBandEvent`, `measurableSet_zeroBandEvent`:
  cylinder and subspace measurability.
- `secondLayerMeasure_twoBallEvent_pos_of_nonempty`, `secondLayerMeasure_zeroOneShellEvent_pos`,
  `secondLayerMeasure_twoBall_inter_zeroOneShell_pos`, `secondLayerMeasure_zeroBandEvent_pos`:
  strict positivity of the second-layer measure on these cylinder events.

## Source correspondence

Formalizes the second-layer cylinder events `η'_{B_2}`, `0'_{B_r \ B_2} 1'_{B_s \ B_r}`, and
`0'_{B_{2R} \ B_2}` used in Section 3 (`sec: Two-layer representation`,
`lemma: relation between first and second layer measure`) and the Appendix
(`rk: boundedfrombelow`) of `main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

section TreeLocalHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Adjacent vertices in a tree differ in distance from the root by at most `1`. -/
theorem vertexLength_adj_le (hG : G.IsTree) {ρ x y : V} (hadj : G.Adj x y) :
    G.vertexLength ρ y ≤ G.vertexLength ρ x + 1 := by
  simp only [SimpleGraph.vertexLength_def]
  rcases adj_dist_cases hG (ρ := ρ) hadj with h | h <;> omega

/-- In a tree with minimum degree at least `2`, every vertex outside a closed ball of radius
`r ≥ 1` has a child at distance one greater from the root. -/
theorem exists_child_of_not_ballFinset_ge_one (hG : G.IsTree) [G.LocallyFinite] {ρ x : V}
    (hdeg : ∀ v, 2 ≤ G.degree v) {r : ℕ} (hr : 1 ≤ r) (hx : x ∉ hG.ballFinset ρ r) :
    ∃ c, G.Adj x c ∧ G.vertexLength ρ c = G.vertexLength ρ x + 1 := by
  have hx_gt : 1 ≤ G.vertexLength ρ x := by rw [hG.mem_ballFinset_iff] at hx; omega
  have hx_ne : x ≠ ρ := by rintro rfl; simp at hx_gt
  have hcard : 0 < (hG.childrenFinset ρ x).card := by
    rw [childrenFinset_card_ne_root hG hx_ne]; have := hdeg x; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
  have hc_child := (hG.mem_childrenFinset_iff).mp hc
  exact ⟨c, hc_child.adj, hc_child.vertexLength_eq⟩

/-- Any vertex equal or adjacent to a member of `B_k(ρ)` belongs to `B_{k+1}(ρ)`. -/
theorem neighbor_ballFinset_succ (hG : G.IsTree) [G.LocallyFinite] {ρ x y : V} {k : ℕ}
    (hx : x ∈ hG.ballFinset ρ k) (hy : y = x ∨ G.Adj x y) :
    y ∈ hG.ballFinset ρ (k + 1) := by
  rw [hG.mem_ballFinset_iff] at hx ⊢
  rcases hy with rfl | hadj
  · omega
  · exact (vertexLength_adj_le hG hadj).trans (by omega)

/-- For `η' ∈ {omegaStar G ρ, 0}`, any configuration agreeing with `η'` on `B_2(ρ)` is fixed
by `removeIsolated G` on `B_2(ρ)`. -/
theorem removeIsolated_ball2_eq_of_eq (hG : G.IsTree) [G.LocallyFinite] {ρ : V}
    (hdeg : ∀ x, 2 ≤ G.degree x) {η' σ : V → Bool}
    (hη' : η' = omegaStar G ρ ∨ η' = fun _ ↦ false)
    (hball : ∀ x ∈ hG.ballFinset ρ 2, σ x = η' x) :
    ∀ x ∈ hG.ballFinset ρ 2, removeIsolated G σ x = η' x := by
  intro x hx
  rcases hη' with rfl | rfl
  · rcases eq_or_ne x ρ with rfl | hx_ne
    · have hcard : 0 < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]; have := hdeg x; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hy2 : y ∈ hG.ballFinset x 2 := by
        rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def,
          SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; omega
      have hx2 : x ∈ hG.ballFinset x 2 := by rw [hG.mem_ballFinset_iff]; simp
      rw [omegaStar_root, removeIsolated_apply_eq_true]
      exact ⟨by rw [hball x hx2]; simp, y, hadj,
        by rw [hball y hy2]; simp [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]⟩
    · have hx_dist : G.dist ρ x ≤ 2 := hG.mem_ballFinset_iff.mp hx
      rcases Nat.lt_or_eq_of_le hx_dist with hlt | heq
      · have hdist1 : G.dist ρ x = 1 := by
          have hpos := hG.connected.pos_dist_of_ne hx_ne.symm; omega
        have hρ2 : ρ ∈ hG.ballFinset ρ 2 := by rw [hG.mem_ballFinset_iff]; simp
        have hos : omegaStar G ρ x = true := (omegaStar_apply_eq_true G ρ x).mpr (by omega)
        rw [hos, removeIsolated_apply_eq_true]
        refine ⟨by rw [hball x hx]; simp [hdist1], ρ,
          (SimpleGraph.dist_eq_one_iff_adj.mp hdist1).symm, by rw [hball ρ hρ2]; simp⟩
      · have hos : omegaStar G ρ x = false := (omegaStar_apply_eq_false G ρ x).mpr (by omega)
        rw [hos, removeIsolated_apply_eq_false]
        exact Or.inl (by rw [hball x hx]; simp [heq])
  · rw [removeIsolated_apply_eq_false]; exact Or.inl (hball x hx)

end TreeLocalHelpers

section SecondLayerEvents

variable {V : Type*} {G : SimpleGraph V}

/-- Second-layer cylinder event fixing the configuration on the closed `2`-ball `B_2(ρ)` to
agree with `η'`. -/
noncomputable def twoBallEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (η' : V → Bool) :
    Set (secondLayerSpace G) :=
  {ξ' | ∀ x ∈ hG.ballFinset ρ 2, ξ'.1 x = η' x}

/-- Definitional unfolding of `twoBallEvent`. -/
theorem twoBallEvent_def (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (η' : V → Bool) :
    twoBallEvent hG ρ η' = {ξ' | ∀ x ∈ hG.ballFinset ρ 2, ξ'.1 x = η' x} := by rfl

/-- Membership characterization for `twoBallEvent`. -/
@[simp, grind =]
theorem mem_twoBallEvent_iff (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {η' : V → Bool}
    {ξ' : secondLayerSpace G} :
    ξ' ∈ twoBallEvent hG ρ η' ↔ ∀ x ∈ hG.ballFinset ρ 2, ξ'.1 x = η' x := by exact Iff.rfl

/-- Second-layer shell event `0'_{B_r \ B_2} 1'_{B_s \ B_r}`. -/
noncomputable def zeroOneShellEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (r s : ℕ) :
    Set (secondLayerSpace G) := by
  classical
  exact {ξ' | (∀ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, ξ'.1 x = false) ∧
    (∀ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, ξ'.1 x = true)}

/-- Definitional unfolding of `zeroOneShellEvent`. -/
theorem zeroOneShellEvent_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (r s : ℕ) :
    zeroOneShellEvent hG ρ r s =
      {ξ' | (∀ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, ξ'.1 x = false) ∧
        (∀ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, ξ'.1 x = true)} := by
  classical rw [zeroOneShellEvent]; ext ξ'; simp [Finset.mem_sdiff]

/-- Membership characterization for `zeroOneShellEvent`. -/
@[simp, grind =]
theorem mem_zeroOneShellEvent_iff (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {r s : ℕ}
    {ξ' : secondLayerSpace G} :
    ξ' ∈ zeroOneShellEvent hG ρ r s ↔
      (∀ x ∈ hG.ballFinset ρ r, x ∉ hG.ballFinset ρ 2 → ξ'.1 x = false) ∧
      (∀ x ∈ hG.ballFinset ρ s, x ∉ hG.ballFinset ρ r → ξ'.1 x = true) := by
  classical
  change ((∀ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, ξ'.1 x = false) ∧
    (∀ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, ξ'.1 x = true)) ↔ _
  simp [Finset.mem_sdiff]

/-- Second-layer conditioning band event `{ξ' | ∀ x ∈ B_{2R} \ B_2, ξ'.1 x = false}`. -/
noncomputable def zeroBandEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    Set (secondLayerSpace G) := by
  classical
  exact {ξ' | ∀ x ∈ hG.ballFinset ρ (2 * R) \ hG.ballFinset ρ 2, ξ'.1 x = false}

/-- Definitional unfolding of `zeroBandEvent`. -/
theorem zeroBandEvent_def [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    zeroBandEvent hG ρ R =
      {ξ' | ∀ x ∈ hG.ballFinset ρ (2 * R) \ hG.ballFinset ρ 2, ξ'.1 x = false} := by
  classical rw [zeroBandEvent]; ext ξ'; simp [Finset.mem_sdiff]

/-- Membership characterization for `zeroBandEvent`. -/
@[simp, grind =]
theorem mem_zeroBandEvent_iff (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {R : ℕ}
    {ξ' : secondLayerSpace G} :
    ξ' ∈ zeroBandEvent hG ρ R ↔
      ∀ x ∈ hG.ballFinset ρ (2 * R), x ∉ hG.ballFinset ρ 2 → ξ'.1 x = false := by
  classical
  change (∀ x ∈ hG.ballFinset ρ (2 * R) \ hG.ballFinset ρ 2, ξ'.1 x = false) ↔ _
  simp [Finset.mem_sdiff]

/-- Any `zeroOneShellEvent` with inner radius `r ≥ 2 * R` lies inside `zeroBandEvent`. -/
theorem zeroOneShellEvent_subset_zeroBandEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {R r s : ℕ} (hr : 2 * R ≤ r) :
    zeroOneShellEvent hG ρ r s ⊆ zeroBandEvent hG ρ R := by
  intro ξ' hξ'
  rw [mem_zeroBandEvent_iff]; intro x hx hx2
  rw [mem_zeroOneShellEvent_iff] at hξ'
  refine hξ'.1 x ?_ hx2
  rw [hG.mem_ballFinset_iff] at hx ⊢; exact hx.trans hr

/-- The all-false configuration lies in `zeroBandEvent hG ρ R`. -/
theorem zero_mem_zeroBandEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    (⟨fun _ ↦ false, zero_mem_secondLayerSpace G⟩ : secondLayerSpace G) ∈
      zeroBandEvent hG ρ R := by
  rw [mem_zeroBandEvent_iff]; intro _ _ _; rfl

/-- `zeroBandEvent hG ρ R` is nonempty. -/
theorem zeroBandEvent_nonempty (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    (zeroBandEvent hG ρ R).Nonempty :=
  ⟨⟨fun _ ↦ false, zero_mem_secondLayerSpace G⟩, zero_mem_zeroBandEvent hG ρ R⟩

private lemma measurableSet_cylinderEventsOn_coord {S : Set (V → Bool)} {Δ : Set V}
    {x : V} (hx : x ∈ Δ) (b : Bool) :
    MeasurableSet[cylinderEventsOn S Δ] {ξ' : S | ξ'.1 x = b} := by
  rw [cylinderEventsOn_def]
  refine ⟨{ω : V → Bool | ω x = b}, ?_, rfl⟩
  exact (measurableSet_singleton b).preimage (measurable_cylinderEvent_apply hx)

/-- `twoBallEvent` is measurable with respect to `cylinderEventsOn` on `B_2(ρ)`. -/
theorem measurableSet_cylinderEventsOn_twoBallEvent (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (η' : V → Bool) :
    MeasurableSet[cylinderEventsOn (secondLayerSpace G) (hG.ballFinset ρ 2 : Set V)]
      (twoBallEvent hG ρ η') := by
  rw [show twoBallEvent hG ρ η' =
      ⋂ x ∈ hG.ballFinset ρ 2, {ξ' : secondLayerSpace G | ξ'.1 x = η' x} from by ext ξ'; simp]
  exact Finset.measurableSet_biInter (hG.ballFinset ρ 2) fun x hx ↦
    measurableSet_cylinderEventsOn_coord hx (η' x)

/-- `twoBallEvent` is measurable in the subspace σ-algebra on `secondLayerSpace G`. -/
theorem measurableSet_twoBallEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (η' : V → Bool) :
    MeasurableSet (twoBallEvent hG ρ η') :=
  cylinderEventsOn_le _ _ _ (measurableSet_cylinderEventsOn_twoBallEvent hG ρ η')

/-- For `2 ≤ r`, `zeroOneShellEvent` is measurable outside `B_2(ρ)`. -/
theorem measurableSet_cylinderEventsOn_compl_zeroOneShellEvent (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    MeasurableSet[cylinderEventsOn (secondLayerSpace G)
        ((hG.ballFinset ρ 2 : Finset V) : Set V)ᶜ]
      (zeroOneShellEvent hG ρ r s) := by
  classical
  rw [zeroOneShellEvent_def, show {ξ' : secondLayerSpace G |
        (∀ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, ξ'.1 x = false) ∧
        (∀ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, ξ'.1 x = true)} =
      (⋂ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, {ξ' | ξ'.1 x = false}) ∩
      (⋂ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, {ξ' | ξ'.1 x = true}) from by ext ξ'; simp]
  refine (Finset.measurableSet_biInter _ fun x hx ↦
    measurableSet_cylinderEventsOn_coord ?_ false).inter
      (Finset.measurableSet_biInter _ fun x hx ↦
        measurableSet_cylinderEventsOn_coord ?_ true)
  · simpa using (Finset.mem_sdiff.mp hx).2
  · have hxr : x ∉ hG.ballFinset ρ r := (Finset.mem_sdiff.mp hx).2
    simpa [hG.mem_ballFinset_iff] using fun h2 ↦ hxr (hG.mem_ballFinset_iff.mpr
      ((hG.mem_ballFinset_iff.mp h2).trans hr))

/-- `zeroOneShellEvent` is measurable in `secondLayerSpace G`. -/
theorem measurableSet_zeroOneShellEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (r s : ℕ) : MeasurableSet (zeroOneShellEvent hG ρ r s) := by
  classical
  rw [zeroOneShellEvent_def, show {ξ' : secondLayerSpace G |
        (∀ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, ξ'.1 x = false) ∧
        (∀ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, ξ'.1 x = true)} =
      (⋂ x ∈ hG.ballFinset ρ r \ hG.ballFinset ρ 2, {ξ' | ξ'.1 x = false}) ∩
      (⋂ x ∈ hG.ballFinset ρ s \ hG.ballFinset ρ r, {ξ' | ξ'.1 x = true}) from by ext ξ'; simp]
  refine (Finset.measurableSet_biInter _ fun x _ ↦ ?_).inter
    (Finset.measurableSet_biInter _ fun x _ ↦ ?_)
  · have h := measurableSet_cylinderEventsOn_coord (S := secondLayerSpace G)
      (Set.mem_univ x) false
    rwa [cylinderEventsOn_univ] at h
  · have h := measurableSet_cylinderEventsOn_coord (S := secondLayerSpace G)
      (Set.mem_univ x) true
    rwa [cylinderEventsOn_univ] at h

/-- `zeroBandEvent` is measurable outside `B_2(ρ)`. -/
theorem measurableSet_cylinderEventsOn_compl_zeroBandEvent (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (R : ℕ) :
    MeasurableSet[cylinderEventsOn (secondLayerSpace G)
        ((hG.ballFinset ρ 2 : Finset V) : Set V)ᶜ]
      (zeroBandEvent hG ρ R) := by
  classical
  rw [zeroBandEvent_def, show {ξ' : secondLayerSpace G |
        ∀ x ∈ hG.ballFinset ρ (2 * R) \ hG.ballFinset ρ 2, ξ'.1 x = false} =
      ⋂ x ∈ hG.ballFinset ρ (2 * R) \ hG.ballFinset ρ 2, {ξ' | ξ'.1 x = false} from by
    ext ξ'; simp]
  exact Finset.measurableSet_biInter _ fun x hx ↦
    measurableSet_cylinderEventsOn_coord (by simpa using (Finset.mem_sdiff.mp hx).2) false

/-- `zeroBandEvent` is measurable in `secondLayerSpace G`. -/
theorem measurableSet_zeroBandEvent (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (R : ℕ) :
    MeasurableSet (zeroBandEvent hG ρ R) :=
  cylinderEventsOn_le _ _ _ (measurableSet_cylinderEventsOn_compl_zeroBandEvent hG ρ R)

private lemma secondLayerMeasure_real_pos_of_cylinder [G.LocallyFinite]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {E : Set (secondLayerSpace G)} (hE : MeasurableSet E)
    (Λ : Finset V) (σ₀ : V → Bool)
    (hsub : {ω : V → Bool | ∀ x ∈ Λ, ω x = σ₀ x} ⊆ removeIsolatedMap G ⁻¹' E) :
    0 < (secondLayerMeasure G p).real E := by
  have hm_pos : 0 < secondLayerMeasure G p E := by
    rw [secondLayerMeasure_apply G p hE]
    exact lt_of_lt_of_le (bernoulliField_cylinder_pos hp Λ σ₀) (measure_mono hsub)
  exact ENNReal.toReal_pos hm_pos.ne' (measure_ne_top _ _)

/-- Any nonempty `twoBallEvent` has strictly positive `secondLayerMeasure` for `p ∈ (0, 1)`. -/
theorem secondLayerMeasure_twoBallEvent_pos_of_nonempty (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {η' : V → Bool}
    (hne : (twoBallEvent hG ρ η').Nonempty) :
    0 < (secondLayerMeasure G p).real (twoBallEvent hG ρ η') := by
  classical
  obtain ⟨ξ', hξ'⟩ := hne
  let σ₀ : V → Bool := fun x ↦ if x ∈ hG.ballFinset ρ 3 then ξ'.1 x else false
  refine secondLayerMeasure_real_pos_of_cylinder hp
    (measurableSet_twoBallEvent hG ρ η') (hG.ballFinset ρ 3) σ₀ fun ω hω ↦ ?_
  rw [Set.mem_preimage, mem_twoBallEvent_iff]; intro x hx
  rw [← (mem_twoBallEvent_iff hG).mp hξ' x hx, coe_removeIsolatedMap]
  have heq : ∀ y ∈ insert x (G.neighborFinset x), ω y = ξ'.1 y := fun y hy ↦ by
    have hy3 : y ∈ hG.ballFinset ρ 3 := neighbor_ballFinset_succ hG hx (by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr ((G.mem_neighborFinset x y).mp hy'))
    rw [hω y hy3]; dsimp only [σ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy3 h]
  cases hξx : ξ'.1 x
  · exact (removeIsolated_apply_eq_false G ω x).mpr (Or.inl (by
      rw [heq x (Finset.mem_insert_self _ _), hξx]))
  · obtain ⟨y, hadj, hy⟩ := (mem_secondLayerSpace_iff).mp ξ'.2 x hξx
    exact (removeIsolated_apply_eq_true G ω x).mpr
      ⟨by rw [heq x (Finset.mem_insert_self _ _), hξx], y, hadj,
       by rw [heq y (Finset.mem_insert_of_mem ((G.mem_neighborFinset x y).mpr hadj)), hy]⟩

/-- For `1 ≤ r < s`, `∀ x, 2 ≤ G.degree x`, and `p ∈ (0, 1)`, `zeroOneShellEvent` has strictly
positive `secondLayerMeasure`. -/
theorem secondLayerMeasure_zeroOneShellEvent_pos (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {r s : ℕ}
    (hr : 1 ≤ r) (hrs : r < s) :
    0 < (secondLayerMeasure G p).real (zeroOneShellEvent hG ρ r s) := by
  classical
  let σ₀ : V → Bool := fun x ↦ decide (x ∈ hG.ballFinset ρ (s + 1) ∧ x ∉ hG.ballFinset ρ r)
  refine secondLayerMeasure_real_pos_of_cylinder hp
    (measurableSet_zeroOneShellEvent hG ρ r s) (hG.ballFinset ρ (s + 1)) σ₀ fun ω hω ↦ ?_
  rw [Set.mem_preimage, mem_zeroOneShellEvent_iff]
  refine ⟨fun x hxr _ ↦ ?_, fun x hxs hxr ↦ ?_⟩
  · have hxs1 : x ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxr ⊢; omega
    rw [coe_removeIsolatedMap, removeIsolated_apply_eq_false]
    exact Or.inl (by rw [hω x hxs1]; exact decide_eq_false (fun h ↦ h.2 hxr))
  · have hxs1 : x ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxs ⊢; omega
    obtain ⟨c, hadj, hclen⟩ := exists_child_of_not_ballFinset_ge_one hG hdeg hr hxr
    have hcs1 : c ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxs ⊢; omega
    have hcr : c ∉ hG.ballFinset ρ r := by rw [hG.mem_ballFinset_iff] at hxr ⊢; omega
    rw [coe_removeIsolatedMap, removeIsolated_apply_eq_true]
    exact ⟨by rw [hω x hxs1]; exact decide_eq_true ⟨hxs1, hxr⟩, c, hadj,
      by rw [hω c hcs1]; exact decide_eq_true ⟨hcs1, hcr⟩⟩

/-- For `2 ≤ r < s`, `∀ x, 2 ≤ G.degree x`, `p ∈ (0, 1)`, and `η' ∈ {omegaStar G ρ, 0}`, the
intersection `twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ r s` has strictly positive
`secondLayerMeasure`. -/
theorem secondLayerMeasure_twoBall_inter_zeroOneShell_pos (hG : G.IsTree) [G.LocallyFinite]
    (ρ : V) (hdeg : ∀ x, 2 ≤ G.degree x) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {r s : ℕ}
    (hr : 2 ≤ r) (hrs : r < s) {η' : V → Bool}
    (hη' : η' = omegaStar G ρ ∨ η' = fun _ ↦ false) :
    0 < (secondLayerMeasure G p).real (twoBallEvent hG ρ η' ∩ zeroOneShellEvent hG ρ r s) := by
  classical
  let σ₀ : V → Bool := fun x ↦
    if x ∈ hG.ballFinset ρ 2 then η' x
    else decide (x ∈ hG.ballFinset ρ (s + 1) ∧ x ∉ hG.ballFinset ρ r)
  refine secondLayerMeasure_real_pos_of_cylinder hp
    ((measurableSet_twoBallEvent hG ρ η').inter (measurableSet_zeroOneShellEvent hG ρ r s))
    (hG.ballFinset ρ (s + 1)) σ₀ fun ω hω ↦ ?_
  have hball : ∀ x ∈ hG.ballFinset ρ 2, ω x = η' x := fun x hx ↦ by
    have hxs1 : x ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hx ⊢; omega
    rw [hω x hxs1]; dsimp only [σ₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  rw [Set.mem_preimage, Set.mem_inter_iff, mem_twoBallEvent_iff, mem_zeroOneShellEvent_iff]
  refine ⟨fun x hx ↦ by
      rw [coe_removeIsolatedMap]
      exact removeIsolated_ball2_eq_of_eq hG hdeg hη' hball x hx,
    ⟨fun x hxr hx2 ↦ ?_, fun x hxs hxr ↦ ?_⟩⟩
  · have hxs1 : x ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxr ⊢; omega
    rw [coe_removeIsolatedMap, removeIsolated_apply_eq_false]
    refine Or.inl (by
      rw [hω x hxs1]; dsimp only [σ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]
      exact decide_eq_false (fun h ↦ h.2 hxr))
  · have hxs1 : x ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxs ⊢; omega
    have hx2 : x ∉ hG.ballFinset ρ 2 := fun h2 ↦ hxr (by
      rw [hG.mem_ballFinset_iff] at h2 ⊢; omega)
    obtain ⟨c, hadj, hclen⟩ := exists_child_of_not_ballFinset_ge_one hG hdeg (by omega) hxr
    have hcs1 : c ∈ hG.ballFinset ρ (s + 1) := by rw [hG.mem_ballFinset_iff] at hxs ⊢; omega
    have hcr : c ∉ hG.ballFinset ρ r := by rw [hG.mem_ballFinset_iff] at hxr ⊢; omega
    have hc2 : c ∉ hG.ballFinset ρ 2 := fun h2 ↦ hcr (by
      rw [hG.mem_ballFinset_iff] at h2 ⊢; omega)
    rw [coe_removeIsolatedMap, removeIsolated_apply_eq_true]
    exact ⟨by
        rw [hω x hxs1]; dsimp only [σ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]
        exact decide_eq_true ⟨hxs1, hxr⟩,
      c, hadj, by
        rw [hω c hcs1]; dsimp only [σ₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2]
        exact decide_eq_true ⟨hcs1, hcr⟩⟩

/-- For `p ∈ (0, 1)`, `zeroBandEvent hG ρ R` has strictly positive `secondLayerMeasure`. -/
theorem secondLayerMeasure_zeroBandEvent_pos (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (R : ℕ) :
    0 < (secondLayerMeasure G p).real (zeroBandEvent hG ρ R) := by
  refine secondLayerMeasure_real_pos_of_cylinder hp
    (measurableSet_zeroBandEvent hG ρ R) (hG.ballFinset ρ (2 * R)) (fun _ ↦ false) fun ω hω ↦ ?_
  rw [Set.mem_preimage, mem_zeroBandEvent_iff]
  intro x hx _; rw [coe_removeIsolatedMap, removeIsolated_apply_eq_false]; exact Or.inl (hω x hx)

end SecondLayerEvents

end Papers.arxiv_2304_03102
