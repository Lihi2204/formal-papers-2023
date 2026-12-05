module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12215.ColoringStep

/-!
# Stage-by-Stage Coloring Invariants and Claims 4--7

Stage-restricted coloring invariants (8)--(11) along a `PlanarSkolemDecomposition`, their base
cases at $\alpha = 0$, preservation across successor stages (Claims 4--7 of Balázs Bursics and
Péter Komjáth, `arXiv:2302.12215v1`, `main.tex`), and preservation at
countable limit stages.

## Main declarations

* `Papers.arxiv_2302_12215.encard_le_two_iff`: characterization of `S.encard ≤ 2` by absence of
  three pairwise distinct elements.
* `Papers.arxiv_2302_12215.StageCond8`, `Papers.arxiv_2302_12215.stageCond8_def`,
  `Papers.arxiv_2302_12215.stageCond8_iff`: stage-$\alpha$ version of condition (8)
  (monochromatic points on a circle with $i \in \phi(C)$ are not antipodal).
* `Papers.arxiv_2302_12215.StageCond9`, `Papers.arxiv_2302_12215.stageCond9_def`,
  `Papers.arxiv_2302_12215.stageCond9_iff`: stage-$\alpha$ version of condition (9)
  ($|f^{-1}(i) \cap C \cap H_\alpha| \le 2$ when $i \notin \phi(C)$).
* `Papers.arxiv_2302_12215.StageCond10`, `Papers.arxiv_2302_12215.stageCond10_def`,
  `Papers.arxiv_2302_12215.stageCond10_iff`: stage-$\alpha$ version of condition (10)
  ($|f^{-1}(i) \cap L \cap H_\alpha| \le 1$ when $i \notin \phi(L)$).
* `Papers.arxiv_2302_12215.StageCond11`, `Papers.arxiv_2302_12215.stageCond11_def`,
  `Papers.arxiv_2302_12215.stageCond11_iff`: stage-$\alpha$ version of condition (11)
  ($f(x) \notin \phi(L) \cap \phi(L')$ at the intersection of perpendicular lines).
* `Papers.arxiv_2302_12215.stageCond8_zero`, `Papers.arxiv_2302_12215.stageCond9_zero`,
  `Papers.arxiv_2302_12215.stageCond10_zero`, `Papers.arxiv_2302_12215.stageCond11_zero`:
  base cases at stage $0$.
* `Papers.arxiv_2302_12215.stageCond8_succ`: Claim 4, successor preservation of (8).
* `Papers.arxiv_2302_12215.stageCond9_succ`: Claim 5, successor preservation of (9).
* `Papers.arxiv_2302_12215.stageCond10_succ`: Claim 6, successor preservation of (10).
* `Papers.arxiv_2302_12215.stageCond11_succ`: Claim 7, successor preservation of (11).
* `Papers.arxiv_2302_12215.stageCond8_limit`, `Papers.arxiv_2302_12215.stageCond9_limit`,
  `Papers.arxiv_2302_12215.stageCond10_limit`, `Papers.arxiv_2302_12215.stageCond11_limit`:
  limit-stage preservation below $\omega_1$.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Conditions (8)--(11) (`main.tex:241-248`): `StageCond8`, `StageCond9`, `StageCond10`,
    `StageCond11`.
  - Claim 4 (`main.tex:342-396`): `stageCond8_succ`.
  - Claim 5 (`main.tex:398-410`): `stageCond9_succ`.
  - Claim 6 (`main.tex:412-423`): `stageCond10_succ`.
  - Claim 7 (`main.tex:425-496`): `stageCond11_succ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Set
open scoped Cardinal Ordinal

/-! ### Cardinality helper for `encard ≤ 2` -/

/-- A set has `encard ≤ 2` if and only if among any three elements of it, two are equal. -/
theorem encard_le_two_iff {α : Type*} {S : Set α} :
    S.encard ≤ 2 ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c := by
  constructor
  · intro h a ha b hb c hc
    by_contra hne
    push Not at hne
    obtain ⟨hab, hac, hbc⟩ := hne
    have hsub : ({a, b, c} : Set α) ⊆ S := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have ha_not : a ∉ ({b, c} : Set α) := by simp [hab, hac]
    have hcard : ({a, b, c} : Set α).encard = 3 := by
      rw [Set.encard_insert_of_notMem ha_not, Set.encard_pair hbc]
      norm_num
    have h32 : (3 : ℕ∞) ≤ 2 := hcard ▸ (Set.encard_le_encard hsub).trans h
    exact absurd h32 (by decide)
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    by_cases hsub : ∃ b ∈ S, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hsub
      have hsubset : S ⊆ ({a, b} : Set α) := by
        intro c hc
        rcases h a ha b hb c hc with h1 | h2 | h3
        · exact False.elim (hba h1.symm)
        · exact Set.mem_insert_iff.mpr (Or.inl h2.symm)
        · exact Set.mem_insert_of_mem a (Set.mem_singleton_iff.mpr h3.symm)
      exact (Set.encard_le_encard hsubset).trans (Set.encard_pair hba.symm).le
    · push Not at hsub
      have hsubset : S ⊆ ({a} : Set α) := fun c hc ↦ Set.mem_singleton_iff.mpr (hsub c hc)
      calc S.encard ≤ ({a} : Set α).encard := Set.encard_le_encard hsubset
        _ = 1 := Set.encard_singleton a
        _ ≤ 2 := by decide

private lemma encard_union_le_two_of_subsingleton {α : Type*} {S₁ S₂ : Set α}
    (h₁ : S₁.Subsingleton) (h₂ : S₂.Subsingleton) : (S₁ ∪ S₂).encard ≤ 2 := by
  calc (S₁ ∪ S₂).encard ≤ S₁.encard + S₂.encard := Set.encard_union_le S₁ S₂
    _ ≤ 1 + 1 := add_le_add (Set.encard_le_one_iff_subsingleton.mpr h₁)
        (Set.encard_le_one_iff_subsingleton.mpr h₂)
    _ = 2 := by norm_num

/-! ### Stage-restricted invariants (8)--(11) -/

section StageConditions

/-- Stage-$\alpha$ restriction of the antipodal-avoidance condition on circles: for every circle
$C \in \mathcal{E}_\alpha$ and $i \in \phi(C)$, no two antipodal points of $C \cap H_\alpha$
both receive color $i$. -/
def StageCond8 (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) : Prop :=
  ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
    ∀ ⦃i : ℕ⦄, i ∈ φ C →
    ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ C ∩ D.points α → y ∈ C ∩ D.points α →
    f x = i → f y = i → ¬ AreAntipodalOn C x y

/-- Definitional unfolding of `StageCond8`. -/
lemma stageCond8_def (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond8 D α f φ ↔
      ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∈ φ C →
        ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ C ∩ D.points α → y ∈ C ∩ D.points α →
        f x = i → f y = i → ¬ AreAntipodalOn C x y := by
  rfl

/-- Characterization of `StageCond8`. -/
@[simp, grind =]
lemma stageCond8_iff {D : PlanarSkolemDecomposition} {α : Ordinal.{0}}
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ} :
    StageCond8 D α f φ ↔
      ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∈ φ C →
        ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ C ∩ D.points α → y ∈ C ∩ D.points α →
        f x = i → f y = i → ¬ AreAntipodalOn C x y := by
  rfl

/-- Stage-$\alpha$ restriction of the circle multiplicity bound: for every circle
$C \in \mathcal{E}_\alpha$ and $i \notin \phi(C)$, at most two points of $C \cap H_\alpha$
have color $i$. -/
def StageCond9 (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) : Prop :=
  ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
    ∀ ⦃i : ℕ⦄, i ∉ φ C → (f ⁻¹' {i} ∩ (C ∩ D.points α)).encard ≤ 2

/-- Definitional unfolding of `StageCond9`. -/
lemma stageCond9_def (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond9 D α f φ ↔
      ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∉ φ C → (f ⁻¹' {i} ∩ (C ∩ D.points α)).encard ≤ 2 := by
  rfl

/-- Characterization of `StageCond9`. -/
@[simp, grind =]
lemma stageCond9_iff {D : PlanarSkolemDecomposition} {α : Ordinal.{0}}
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ} :
    StageCond9 D α f φ ↔
      ∀ ⦃C : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarCircle C → C ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∉ φ C → (f ⁻¹' {i} ∩ (C ∩ D.points α)).encard ≤ 2 := by
  rfl

/-- Stage-$\alpha$ restriction of the line multiplicity bound: for every line
$L \in \mathcal{E}_\alpha$ and $i \notin \phi(L)$, at most one point of $L \cap H_\alpha$
has color $i$. -/
def StageCond10 (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) : Prop :=
  ∀ ⦃L : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarLine L → L ∈ D.curves α →
    ∀ ⦃i : ℕ⦄, i ∉ φ L → (f ⁻¹' {i} ∩ (L ∩ D.points α)).Subsingleton

/-- Definitional unfolding of `StageCond10`. -/
lemma stageCond10_def (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond10 D α f φ ↔
      ∀ ⦃L : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarLine L → L ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∉ φ L → (f ⁻¹' {i} ∩ (L ∩ D.points α)).Subsingleton := by
  rfl

/-- Characterization of `StageCond10`. -/
@[simp, grind =]
lemma stageCond10_iff {D : PlanarSkolemDecomposition} {α : Ordinal.{0}}
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ} :
    StageCond10 D α f φ ↔
      ∀ ⦃L : Set (EuclideanSpace ℝ (Fin 2))⦄, IsPlanarLine L → L ∈ D.curves α →
        ∀ ⦃i : ℕ⦄, i ∉ φ L → (f ⁻¹' {i} ∩ (L ∩ D.points α)).Subsingleton := by
  rfl

/-- Stage-$\alpha$ restriction of the perpendicular-intersection condition: for perpendicular
lines $L, L' \in \mathcal{E}_\alpha$ meeting at $x$, $f(x) \notin \phi(L) \cap \phi(L')$. -/
def StageCond11 (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) : Prop :=
  ∀ ⦃L L' : Set (EuclideanSpace ℝ (Fin 2))⦄, ArePerpLines L L' →
    L ∈ D.curves α → L' ∈ D.curves α →
    ∀ ⦃x : EuclideanSpace ℝ (Fin 2)⦄, x ∈ L ∩ L' → f x ∉ φ L ∩ φ L'

/-- Definitional unfolding of `StageCond11`. -/
lemma stageCond11_def (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond11 D α f φ ↔
      ∀ ⦃L L' : Set (EuclideanSpace ℝ (Fin 2))⦄, ArePerpLines L L' →
        L ∈ D.curves α → L' ∈ D.curves α →
        ∀ ⦃x : EuclideanSpace ℝ (Fin 2)⦄, x ∈ L ∩ L' → f x ∉ φ L ∩ φ L' := by
  rfl

/-- Characterization of `StageCond11`. -/
@[simp, grind =]
lemma stageCond11_iff {D : PlanarSkolemDecomposition} {α : Ordinal.{0}}
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ} :
    StageCond11 D α f φ ↔
      ∀ ⦃L L' : Set (EuclideanSpace ℝ (Fin 2))⦄, ArePerpLines L L' →
        L ∈ D.curves α → L' ∈ D.curves α →
        ∀ ⦃x : EuclideanSpace ℝ (Fin 2)⦄, x ∈ L ∩ L' → f x ∉ φ L ∩ φ L' := by
  rfl

/-! ### Base cases at stage 0 -/

/-- Base case at stage `0`: `StageCond8` holds vacuously because `D.curves 0 = ∅`. -/
theorem stageCond8_zero (D : PlanarSkolemDecomposition)
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond8 D 0 f φ := by
  intro C _ hC
  rw [D.curves_zero] at hC
  exact hC.elim

/-- Base case at stage `0`: `StageCond9` holds vacuously because `D.curves 0 = ∅`. -/
theorem stageCond9_zero (D : PlanarSkolemDecomposition)
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond9 D 0 f φ := by
  intro C _ hC
  rw [D.curves_zero] at hC
  exact hC.elim

/-- Base case at stage `0`: `StageCond10` holds vacuously because `D.curves 0 = ∅`. -/
theorem stageCond10_zero (D : PlanarSkolemDecomposition)
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond10 D 0 f φ := by
  intro L _ hL
  rw [D.curves_zero] at hL
  exact hL.elim

/-- Base case at stage `0`: `StageCond11` holds vacuously because `D.curves 0 = ∅`. -/
theorem stageCond11_zero (D : PlanarSkolemDecomposition)
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ) :
    StageCond11 D 0 f φ := by
  intro L _ _ hL
  rw [D.curves_zero] at hL
  exact hL.elim

end StageConditions

/-! ### Successor preservation: Claims 4--7 -/

section SuccessorPreservation

private lemma stageCond8_succ_case2_wlog (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) {f : EuclideanSpace ℝ (Fin 2) → ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h7 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃e⦄, e ∈ D.curves α → x ∈ e → f x ∈ φ e)
    (hφ_circle : ∀ ⦃C⦄, C ∈ D.curves (α + 1) \ D.curves α → IsPlanarCircle C →
      φ C = stepCurveAvail D α f C)
    (h10 : StageCond10 D α f φ) (h11 : StageCond11 D α f φ)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPlanarCircle C)
    (hC_mem : C ∈ D.curves (α + 1) \ D.curves α) {i : ℕ} (hi : i ∈ φ C)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ C ∩ D.points α)
    (hy : y ∈ C ∩ (D.points (α + 1) \ D.points α))
    (hfx : f x = i) (hfy : f y = i) (hanti : AreAntipodalOn C x y) : False := by
  have hφC : φ C = stepCurveAvail D α f C := hφ_circle hC_mem hC
  rw [hφC, stepCurveAvail_circle_eq D α f hC] at hi
  split_ifs at hi with hcase
  · obtain ⟨u, hu, z, hz, huz, hfuz⟩ := hcase
    have hx_or : x = u ∨ x = z := by
      rcases D.curves_succ_diff_circle_inter_le_two hα hC_mem hC x hx u hu z hz with
        rfl | rfl | h
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (huz h)
    have hex_z' : ∃ z' ∈ C ∩ D.points α, z' ≠ x ∧ f z' = i := by
      rcases hx_or with rfl | rfl
      · exact ⟨z, hz, huz.symm, hfuz.symm.trans hfx⟩
      · exact ⟨u, hu, huz, hfuz.trans hfx⟩
    obtain ⟨z', hz', hzx, hfz'⟩ := hex_z'
    have hzy : z' ≠ y := fun h ↦ hy.2.2 (h ▸ hz'.2)
    let L : Set (EuclideanSpace ℝ (Fin 2)) := rulerLine x z'
    let L' : Set (EuclideanSpace ℝ (Fin 2)) := rulerLine z' y
    have hL_crv : L ∈ D.curves α := D.rulerLine_mem_curves hα hx.2 hz'.2 hzx.symm
    have hperp : ArePerpLines L L' := arePerpLines_of_antipodalOn hanti hz'.1 hzx hzy
    have hL'_crv : L' ∈ D.curves α :=
      D.perpLine_mem_curves_of_arePerpLines hα hperp hL_crv hz'.2
        (right_mem_rulerLine x z') (left_mem_rulerLine z' y)
    have hiL : i ∈ φ L := by
      by_contra hnot
      have hsub := h10 hperp.isPlanarLine_left hL_crv hnot
      have hxz' : x = z' := hsub
        ⟨hfx, left_mem_rulerLine x z', hx.2⟩
        ⟨hfz', right_mem_rulerLine x z', hz'.2⟩
      exact hzx hxz'.symm
    have hiL' : i ∈ φ L' := hfy ▸ h7 hy.2 hL'_crv (right_mem_rulerLine z' y)
    exact h11 hperp hL_crv hL'_crv ⟨right_mem_rulerLine x z', left_mem_rulerLine z' y⟩
      ⟨hfz'.symm ▸ hiL, hfz'.symm ▸ hiL'⟩
  · exact hi ⟨x, hx, hfx⟩

/-- Successor preservation of `StageCond8`: if stage `α < ω₁` satisfies `StageCond8`,
`StageCond10`, and `StageCond11`, and the stage-`α` extension is injective on
$H_{\alpha+1} \setminus H_\alpha$, sends points on old curves into `φ e`, and uses
`stepCurveAvail` on new circles, then stage `α + 1` satisfies `StageCond8`. -/
theorem stageCond8_succ (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h6 : (D.points (α + 1) \ D.points α).InjOn f)
    (h7 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃e⦄, e ∈ D.curves α → x ∈ e → f x ∈ φ e)
    (hφ_circle : ∀ ⦃C⦄, C ∈ D.curves (α + 1) \ D.curves α → IsPlanarCircle C →
      φ C = stepCurveAvail D α f C)
    (h8 : StageCond8 D α f φ) (h10 : StageCond10 D α f φ) (h11 : StageCond11 D α f φ) :
    StageCond8 D (α + 1) f φ := by
  intro C hC hC_mem i hi x y hx hy hfx hfy hanti
  by_cases hC_old : C ∈ D.curves α
  · by_cases hx0 : x ∈ D.points α
    · have hy0 : y ∈ D.points α :=
        D.antipodal_mem_points_of_areAntipodalOn hα hC_old hanti hx0
      exact h8 hC hC_old hi ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩ hfx hfy hanti
    · by_cases hy0 : y ∈ D.points α
      · have hx0' : x ∈ D.points α :=
          D.antipodal_mem_points_of_areAntipodalOn hα hC_old hanti.symm hy0
        exact hx0 hx0'
      · exact hanti.ne (h6 ⟨hx.2, hx0⟩ ⟨hy.2, hy0⟩ (hfx.trans hfy.symm))
  · have hC_diff : C ∈ D.curves (α + 1) \ D.curves α := ⟨hC_mem, hC_old⟩
    by_cases hx0 : x ∈ D.points α <;> by_cases hy0 : y ∈ D.points α
    · exact hC_old (D.circle_mem_curves_of_areAntipodalOn hα hanti hx0 hy0)
    · exact stageCond8_succ_case2_wlog D hα h7 hφ_circle h10 h11 hC hC_diff hi
        ⟨hx.1, hx0⟩ ⟨hy.1, hy.2, hy0⟩ hfx hfy hanti
    · exact stageCond8_succ_case2_wlog D hα h7 hφ_circle h10 h11 hC hC_diff hi
        ⟨hy.1, hy0⟩ ⟨hx.1, hx.2, hx0⟩ hfy hfx hanti.symm
    · exact hanti.ne (h6 ⟨hx.2, hx0⟩ ⟨hy.2, hy0⟩ (hfx.trans hfy.symm))

/-- Successor preservation of `StageCond9`: if stage `α` satisfies `StageCond9` and the
stage-`α` extension is injective on $H_{\alpha+1} \setminus H_\alpha$, sends points on old curves
into `φ e`, and uses `stepCurveAvail` on new circles, then stage `α + 1` satisfies
`StageCond9`. -/
theorem stageCond9_succ (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h6 : (D.points (α + 1) \ D.points α).InjOn f)
    (h7 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃e⦄, e ∈ D.curves α → x ∈ e → f x ∈ φ e)
    (hφ_circle : ∀ ⦃C⦄, C ∈ D.curves (α + 1) \ D.curves α → IsPlanarCircle C →
      φ C = stepCurveAvail D α f C)
    (h9 : StageCond9 D α f φ) :
    StageCond9 D (α + 1) f φ := by
  intro C hC hC_mem i hi
  by_cases hC_old : C ∈ D.curves α
  · have hsub : f ⁻¹' {i} ∩ (C ∩ D.points (α + 1)) ⊆ f ⁻¹' {i} ∩ (C ∩ D.points α) := by
      rintro x ⟨hfx, hxC, hx1⟩
      by_cases hx0 : x ∈ D.points α
      · exact ⟨hfx, hxC, hx0⟩
      · exact False.elim (hi (hfx ▸ h7 ⟨hx1, hx0⟩ hC_old hxC))
    exact (Set.encard_le_encard hsub).trans (h9 hC hC_old hi)
  · have hC_diff : C ∈ D.curves (α + 1) \ D.curves α := ⟨hC_mem, hC_old⟩
    rw [hφ_circle hC_diff hC, stepCurveAvail_circle_eq D α f hC] at hi
    split_ifs at hi with hcase
    · exact False.elim (hi (Set.mem_univ i))
    · have hsub1 : (f ⁻¹' {i} ∩ (C ∩ D.points α)).Subsingleton := by
        intro x hx y hy
        by_contra hne
        exact hcase ⟨x, hx.2, y, hy.2, hne, hx.1.trans hy.1.symm⟩
      have hsub2 : (f ⁻¹' {i} ∩ (C ∩ (D.points (α + 1) \ D.points α))).Subsingleton := by
        intro x hx y hy
        exact h6 hx.2.2 hy.2.2 (hx.1.trans hy.1.symm)
      have hunion : f ⁻¹' {i} ∩ (C ∩ D.points (α + 1)) ⊆
          (f ⁻¹' {i} ∩ (C ∩ D.points α)) ∪
            (f ⁻¹' {i} ∩ (C ∩ (D.points (α + 1) \ D.points α))) := by
        rintro x ⟨hfx, hxC, hx1⟩
        by_cases hx0 : x ∈ D.points α
        · exact Or.inl ⟨hfx, hxC, hx0⟩
        · exact Or.inr ⟨hfx, hxC, hx1, hx0⟩
      exact (Set.encard_le_encard hunion).trans
        (encard_union_le_two_of_subsingleton hsub1 hsub2)

/-- Successor preservation of `StageCond10`: if stage `α < ω₁` satisfies `StageCond10` and the
stage-`α` extension is injective on $H_{\alpha+1} \setminus H_\alpha$, sends points on old curves
into `φ e`, and uses `stepCurveAvail` on new lines, then stage `α + 1` satisfies
`StageCond10`. -/
theorem stageCond10_succ (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h6 : (D.points (α + 1) \ D.points α).InjOn f)
    (h7 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃e⦄, e ∈ D.curves α → x ∈ e → f x ∈ φ e)
    (hφ_line : ∀ ⦃L⦄, L ∈ D.curves (α + 1) \ D.curves α → IsPlanarLine L →
      φ L = stepCurveAvail D α f L)
    (h10 : StageCond10 D α f φ) :
    StageCond10 D (α + 1) f φ := by
  intro L hL hL_mem i hi a ha b hb
  by_cases hL_old : L ∈ D.curves α
  · have ha0 : a ∈ D.points α := by
      by_contra ha_not
      exact hi (ha.1 ▸ h7 ⟨ha.2.2, ha_not⟩ hL_old ha.2.1)
    have hb0 : b ∈ D.points α := by
      by_contra hb_not
      exact hi (hb.1 ▸ h7 ⟨hb.2.2, hb_not⟩ hL_old hb.2.1)
    exact h10 hL hL_old hi ⟨ha.1, ha.2.1, ha0⟩ ⟨hb.1, hb.2.1, hb0⟩
  · have hL_diff : L ∈ D.curves (α + 1) \ D.curves α := ⟨hL_mem, hL_old⟩
    rw [hφ_line hL_diff hL, stepCurveAvail_line_eq D α f hL] at hi
    split_ifs at hi with hcase
    · have hi_old : i ∉ f '' (L ∩ D.points α) := fun h ↦ hi (Or.inr h)
      have ha_not : a ∉ D.points α := fun ha0 ↦
        hi_old ⟨a, ⟨ha.2.1, ha0⟩, ha.1⟩
      have hb_not : b ∉ D.points α := fun hb0 ↦
        hi_old ⟨b, ⟨hb.2.1, hb0⟩, hb.1⟩
      exact h6 ⟨ha.2.2, ha_not⟩ ⟨hb.2.2, hb_not⟩ (ha.1.trans hb.1.symm)
    · by_cases ha0 : a ∈ D.points α <;> by_cases hb0 : b ∈ D.points α
      · exact D.curves_succ_diff_line_inter_subsingleton hα hL_diff hL
          ⟨ha.2.1, ha0⟩ ⟨hb.2.1, hb0⟩
      · exact False.elim (hcase ⟨a, ⟨ha.2.1, ha0⟩, b, ⟨hb.2.1, hb.2.2, hb0⟩,
          hb.1.trans ha.1.symm⟩)
      · exact False.elim (hcase ⟨b, ⟨hb.2.1, hb0⟩, a, ⟨ha.2.1, ha.2.2, ha0⟩,
          ha.1.trans hb.1.symm⟩)
      · exact h6 ⟨ha.2.2, ha0⟩ ⟨hb.2.2, hb0⟩ (ha.1.trans hb.1.symm)

private lemma stageCond11_succ_case2_wlog (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) {f : EuclideanSpace ℝ (Fin 2) → ℕ}
    {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h12 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃L⦄, IsPlanarLine L → L ∈ D.curves α → x ∈ L →
      ∀ ⦃y⦄, y ∈ perpLineThrough L x ∩ D.points α → f x ≠ f y)
    (hφ_line : ∀ ⦃L⦄, L ∈ D.curves (α + 1) \ D.curves α → IsPlanarLine L →
      φ L = stepCurveAvail D α f L)
    {L L' : Set (EuclideanSpace ℝ (Fin 2))} (hperp : ArePerpLines L L')
    (hL_old : L ∈ D.curves α) (hL'_diff : L' ∈ D.curves (α + 1) \ D.curves α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ L ∩ L') (hx_stage : x ∈ D.points (α + 1))
    (hx_mem : f x ∈ φ L') : False := by
  have hx_not : x ∉ D.points α := fun hx0 ↦
    hL'_diff.2 (D.perpLine_mem_curves_of_arePerpLines hα hperp hL_old hx0 hx.1 hx.2)
  have hx_diff : x ∈ D.points (α + 1) \ D.points α := ⟨hx_stage, hx_not⟩
  have hL'_perp : L' = perpLineThrough L x := eq_perpLineThrough_of_arePerpLines hperp hx.2
  rw [hφ_line hL'_diff hperp.isPlanarLine_right,
    stepCurveAvail_line_eq D α f hperp.isPlanarLine_right] at hx_mem
  split_ifs at hx_mem with hcase
  · rcases hx_mem with hnot | ⟨y, hy, hfy⟩
    · exact hnot ⟨x, ⟨hx.2, hx_diff⟩, rfl⟩
    · rw [hL'_perp] at hy
      exact h12 hx_diff hperp.isPlanarLine_left hL_old hx.1 hy hfy.symm
  · exact hx_mem ⟨x, ⟨hx.2, hx_stage⟩, rfl⟩

/-- Successor preservation of `StageCond11`: if stage `α < ω₁` satisfies `StageCond11`, the
stage-`(α + 1)` extension is injective on $H_{\alpha+1} \setminus H_\alpha$, avoids colors on
perpendicular intersections in $H_\alpha$, uses `stepCurveAvail` on new lines, and stage `α + 1`
already satisfies `StageCond8` and `StageCond9`, then stage `α + 1` satisfies `StageCond11`. -/
theorem stageCond11_succ (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (h6 : (D.points (α + 1) \ D.points α).InjOn f)
    (h12 : ∀ ⦃x⦄, x ∈ D.points (α + 1) \ D.points α →
      ∀ ⦃L⦄, IsPlanarLine L → L ∈ D.curves α → x ∈ L →
      ∀ ⦃y⦄, y ∈ perpLineThrough L x ∩ D.points α → f x ≠ f y)
    (hφ_line : ∀ ⦃L⦄, L ∈ D.curves (α + 1) \ D.curves α → IsPlanarLine L →
      φ L = stepCurveAvail D α f L)
    (h11 : StageCond11 D α f φ) (h8_succ : StageCond8 D (α + 1) f φ)
    (h9_succ : StageCond9 D (α + 1) f φ) :
    StageCond11 D (α + 1) f φ := by
  intro L L' hperp hL_mem hL'_mem x hx hmem
  have hx_stage : x ∈ D.points (α + 1) :=
    D.inter_subset_points (add_one_lt_omega_one hα) hL_mem hL'_mem hperp.ne hx
  by_cases hL_old : L ∈ D.curves α <;> by_cases hL'_old : L' ∈ D.curves α
  · exact h11 hperp hL_old hL'_old hx hmem
  · exact stageCond11_succ_case2_wlog D hα h12 hφ_line hperp hL_old
      ⟨hL'_mem, hL'_old⟩ hx hx_stage hmem.2
  · exact stageCond11_succ_case2_wlog D hα h12 hφ_line hperp.symm hL'_old
      ⟨hL_mem, hL_old⟩ ⟨hx.2, hx.1⟩ hx_stage hmem.1
  · have hL_diff : L ∈ D.curves (α + 1) \ D.curves α := ⟨hL_mem, hL_old⟩
    have hL'_diff : L' ∈ D.curves (α + 1) \ D.curves α := ⟨hL'_mem, hL'_old⟩
    have hL := hperp.isPlanarLine_left
    have hL' := hperp.isPlanarLine_right
    have hmem1 := hmem.1
    have hmem2 := hmem.2
    rw [hφ_line hL_diff hL, stepCurveAvail_line_eq D α f hL] at hmem1
    rw [hφ_line hL'_diff hL', stepCurveAvail_line_eq D α f hL'] at hmem2
    by_cases hx0 : x ∈ D.points α
    · have hex_y : ∃ y ∈ L ∩ (D.points (α + 1) \ D.points α), f y = f x := by
        split_ifs at hmem1 with hcase1
        · obtain ⟨y₀, hy₀, y, hy, hfy⟩ := hcase1
          have hy₀x : y₀ = x :=
            D.curves_succ_diff_line_inter_subsingleton hα hL_diff hL hy₀ ⟨hx.1, hx0⟩
          exact ⟨y, hy, hfy.trans (congrArg f hy₀x)⟩
        · exact False.elim (hmem1 ⟨x, ⟨hx.1, hx_stage⟩, rfl⟩)
      have hex_z : ∃ z ∈ L' ∩ (D.points (α + 1) \ D.points α), f z = f x := by
        split_ifs at hmem2 with hcase2
        · obtain ⟨z₀, hz₀, z, hz, hfz⟩ := hcase2
          have hz₀x : z₀ = x :=
            D.curves_succ_diff_line_inter_subsingleton hα hL'_diff hL' hz₀ ⟨hx.2, hx0⟩
          exact ⟨z, hz, hfz.trans (congrArg f hz₀x)⟩
        · exact False.elim (hmem2 ⟨x, ⟨hx.2, hx_stage⟩, rfl⟩)
      obtain ⟨y, hy, hfy⟩ := hex_y
      obtain ⟨z, hz, hfz⟩ := hex_z
      have hyz : y ≠ z := by
        intro heq
        subst heq
        obtain ⟨u, _, hu_uniq⟩ := hperp.existsUnique_inter
        have hyu : y = u := hu_uniq y ⟨hy.1, hz.1⟩
        have hxu : x = u := hu_uniq x hx
        exact hy.2.2 ((hyu.trans hxu.symm) ▸ hx0)
      exact hyz (h6 hy.2 hz.2 (hfy.trans hfz.symm))
    · have hx_diff : x ∈ D.points (α + 1) \ D.points α := ⟨hx_stage, hx0⟩
      have hex_y : ∃ y ∈ L ∩ D.points α, f y = f x := by
        split_ifs at hmem1 with hcase1
        · rcases hmem1 with hnot | ⟨y, hy, hfy⟩
          · exact False.elim (hnot ⟨x, ⟨hx.1, hx_diff⟩, rfl⟩)
          · exact ⟨y, hy, hfy⟩
        · exact False.elim (hmem1 ⟨x, ⟨hx.1, hx_stage⟩, rfl⟩)
      have hex_z : ∃ z ∈ L' ∩ D.points α, f z = f x := by
        split_ifs at hmem2 with hcase2
        · rcases hmem2 with hnot | ⟨z, hz, hfz⟩
          · exact False.elim (hnot ⟨x, ⟨hx.2, hx_diff⟩, rfl⟩)
          · exact ⟨z, hz, hfz⟩
        · exact False.elim (hmem2 ⟨x, ⟨hx.2, hx_stage⟩, rfl⟩)
      obtain ⟨y, hy, hfy⟩ := hex_y
      obtain ⟨z, hz, hfz⟩ := hex_z
      have hyx : y ≠ x := fun h ↦ hx0 (h ▸ hy.2)
      have hzx : z ≠ x := fun h ↦ hx0 (h ▸ hz.2)
      have hyz : y ≠ z := by
        intro heq
        subst heq
        obtain ⟨u, _, hu_uniq⟩ := hperp.existsUnique_inter
        exact hyx ((hu_uniq y ⟨hy.1, hz.1⟩).trans (hu_uniq x hx).symm)
      have hrt : IsRightTriangle y x z := by
        refine isRightTriangle_iff.mpr ⟨hyx, hzx, ?_⟩
        exact (arePerpLines_iff.mp hperp).2.2 y hy.1 x hx.1 z hz.1 x hx.2
      have hnc := hrt.not_collinear
      let C : Set (EuclideanSpace ℝ (Fin 2)) := circumcircleOfTriple y x z
      have hC_crv : C ∈ D.curves (α + 1) :=
        D.circumcircle_mem_curves (add_one_lt_omega_one hα)
          (D.points_mono le_self_add hy.2) hx_stage (D.points_mono le_self_add hz.2) hnc
      have hC : IsPlanarCircle C := isPlanarCircle_circumcircleOfTriple hnc
      obtain ⟨hyC, hxC, hzC⟩ := mem_circumcircleOfTriple hnc
      have hiC : f x ∈ φ C := by
        by_contra hnot
        have hle := h9_succ hC hC_crv hnot
        have htri := encard_le_two_iff.mp hle
          y ⟨hfy, hyC, D.points_mono le_self_add hy.2⟩
          x ⟨rfl, hxC, hx_stage⟩
          z ⟨hfz, hzC, D.points_mono le_self_add hz.2⟩
        rcases htri with h | h | h
        · exact hyx h
        · exact hyz h
        · exact hzx h.symm
      have hanti : AreAntipodalOn C y z :=
        areAntipodalOn_of_mem_circle_of_isRightTriangle hC hyC hxC hzC hrt
      exact h8_succ hC hC_crv hiC
        ⟨hyC, D.points_mono le_self_add hy.2⟩
        ⟨hzC, D.points_mono le_self_add hz.2⟩
        hfy hfz hanti

end SuccessorPreservation

/-! ### Limit preservation below $\omega_1$ -/

section LimitPreservation

private lemma exists_common_stage_three {D : PlanarSkolemDecomposition} {o : Ordinal.{0}}
    (ho_lt : o < ω₁) (ho : Order.IsSuccLimit o)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ D.curves o)
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ D.points o) (hx₂ : x₂ ∈ D.points o) (hx₃ : x₃ ∈ D.points o) :
    ∃ γ < o, C ∈ D.curves γ ∧ x₁ ∈ D.points γ ∧ x₂ ∈ D.points γ ∧ x₃ ∈ D.points γ := by
  rw [D.curves_limit ho_lt ho] at hC
  rw [D.points_limit ho_lt ho] at hx₁ hx₂ hx₃
  obtain ⟨⟨β₀, hβ₀⟩, hC₀⟩ := Set.mem_iUnion.mp hC
  obtain ⟨⟨β₁, hβ₁⟩, hx₁'⟩ := Set.mem_iUnion.mp hx₁
  obtain ⟨⟨β₂, hβ₂⟩, hx₂'⟩ := Set.mem_iUnion.mp hx₂
  obtain ⟨⟨β₃, hβ₃⟩, hx₃'⟩ := Set.mem_iUnion.mp hx₃
  let γ := max β₀ (max β₁ (max β₂ β₃))
  have hγ : γ < o := max_lt hβ₀ (max_lt hβ₁ (max_lt hβ₂ hβ₃))
  exact ⟨γ, hγ,
    D.curves_mono (le_max_left _ _) hC₀,
    D.points_mono ((le_max_left _ _).trans (le_max_right _ _)) hx₁',
    D.points_mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hx₂',
    D.points_mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hx₃'⟩

/-- Limit preservation of `StageCond8` at countable limit ordinals `o < ω₁`. -/
theorem stageCond8_limit (D : PlanarSkolemDecomposition) {o : Ordinal.{0}}
    (ho_lt : o < ω₁) (ho : Order.IsSuccLimit o)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (ih : ∀ β < o, StageCond8 D β f φ) :
    StageCond8 D o f φ := by
  intro C hC hC_mem i hi x y hx hy hfx hfy hanti
  obtain ⟨γ, hγ, hCγ, hxγ, hyγ, _⟩ :=
    exists_common_stage_three ho_lt ho hC_mem hx.2 hy.2 hx.2
  exact ih γ hγ hC hCγ hi ⟨hx.1, hxγ⟩ ⟨hy.1, hyγ⟩ hfx hfy hanti

/-- Limit preservation of `StageCond9` at countable limit ordinals `o < ω₁`. -/
theorem stageCond9_limit (D : PlanarSkolemDecomposition) {o : Ordinal.{0}}
    (ho_lt : o < ω₁) (ho : Order.IsSuccLimit o)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (ih : ∀ β < o, StageCond9 D β f φ) :
    StageCond9 D o f φ := by
  intro C hC hC_mem i hi
  rw [encard_le_two_iff]
  intro a ha b hb c hc
  obtain ⟨γ, hγ, hCγ, haγ, hbγ, hcγ⟩ :=
    exists_common_stage_three ho_lt ho hC_mem ha.2.2 hb.2.2 hc.2.2
  exact encard_le_two_iff.mp (ih γ hγ hC hCγ hi)
    a ⟨ha.1, ha.2.1, haγ⟩ b ⟨hb.1, hb.2.1, hbγ⟩ c ⟨hc.1, hc.2.1, hcγ⟩

/-- Limit preservation of `StageCond10` at countable limit ordinals `o < ω₁`. -/
theorem stageCond10_limit (D : PlanarSkolemDecomposition) {o : Ordinal.{0}}
    (ho_lt : o < ω₁) (ho : Order.IsSuccLimit o)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (ih : ∀ β < o, StageCond10 D β f φ) :
    StageCond10 D o f φ := by
  intro L hL hL_mem i hi a ha b hb
  obtain ⟨γ, hγ, hLγ, haγ, hbγ, _⟩ :=
    exists_common_stage_three ho_lt ho hL_mem ha.2.2 hb.2.2 ha.2.2
  exact ih γ hγ hL hLγ hi ⟨ha.1, ha.2.1, haγ⟩ ⟨hb.1, hb.2.1, hbγ⟩

/-- Limit preservation of `StageCond11` at countable limit ordinals `o < ω₁`. -/
theorem stageCond11_limit (D : PlanarSkolemDecomposition) {o : Ordinal.{0}}
    (ho_lt : o < ω₁) (ho : Order.IsSuccLimit o)
    {f : EuclideanSpace ℝ (Fin 2) → ℕ} {φ : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ}
    (ih : ∀ β < o, StageCond11 D β f φ) :
    StageCond11 D o f φ := by
  intro L L' hperp hL_mem hL'_mem x hx hmem
  rw [D.curves_limit ho_lt ho] at hL_mem hL'_mem
  obtain ⟨⟨β₁, hβ₁⟩, hL₁⟩ := Set.mem_iUnion.mp hL_mem
  obtain ⟨⟨β₂, hβ₂⟩, hL'₂⟩ := Set.mem_iUnion.mp hL'_mem
  exact ih (max β₁ β₂) (max_lt hβ₁ hβ₂) hperp
    (D.curves_mono (le_max_left _ _) hL₁) (D.curves_mono (le_max_right _ _) hL'₂) hx hmem

end LimitPreservation

end Papers.arxiv_2302_12215
