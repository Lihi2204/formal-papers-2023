module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.BackdoorAdjustment
public import Papers.arxiv_2310_14691.TimeSeriesGraphs

/-!
# Problem Setup, Adjustment Formula, and Universal Backdoor Soundness

Formalizes the finite adjustment formula and universal backdoor identifiability setup of Assaad,
Devijver, Gaussier, Gössler, and Meynaoui (`arXiv:2310.14691`, UAI 2024 camera-ready source
`Identification_Summary_UAI24_Camera_Ready.tex`) on
`PaperLib.Statistics.Causal.BackdoorAdjustment` under standard Lean axioms.

## Main declarations

- `singletonConfig`, `backdoorAdjustmentSum`,
  `interventional_eq_backdoorAdjustmentSum_of_isBackDoorSet`.
- `IsDoFreeIdentifiable`, `IsValidAdjustmentSetOver`,
  `isDoFreeIdentifiable_of_isValidAdjustmentSetOver`, `IsBackdoorOverCandidates`.
- `interventional_eq_observational_of_forall_nonDescendant`,
  `nonDescendant_isDoFreeIdentifiable`, `backdoor_over_candidates_sound`.
- `exampleTwoSeriesFTCG_backdoor_witness`.

## Source correspondence

- `\label{sec:setup}` (`Identification_Summary_UAI24_Camera_Ready.tex:243-310`): finite-window
  setup for interventional identifiability.
- Equation `(1)`: `backdoorAdjustmentSum`,
  `interventional_eq_backdoorAdjustmentSum_of_isBackDoorSet`.
- Definition 4 (`Identifiability of total effects in ESCGs and SCGs`, `269-270`):
  `IsDoFreeIdentifiable`.
- Definition 5 (`Backdoor criterion over all candidate FTCGs`, `283-292`):
  `IsBackdoorOverCandidates`.
- Corollary 1 (`298-302`): `backdoor_over_candidates_sound`, `IsValidAdjustmentSetOver`,
  `isDoFreeIdentifiable_of_isValidAdjustmentSetOver`.

## Formalization Notes

None.
-/

public section

open Function Relation ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2310_14691

section FiniteAdjustmentFormula

/-- Canonical extension of a single assignment `y₀ ↦ b₀` to a full configuration on `U`. -/
noncomputable def singletonConfig {U : Type*} {α : U → Type*} [∀ v, Nonempty (α v)]
    (y₀ : U) (b₀ : α y₀) (v : U) : α v := by
  classical
  exact if hv : v = y₀ then hv ▸ b₀ else Classical.arbitrary (α v)

/-- `singletonConfig y₀ b₀` evaluates to `b₀` at `y₀`. -/
@[simp] theorem singletonConfig_self {U : Type*} {α : U → Type*} [∀ v, Nonempty (α v)]
    (y₀ : U) (b₀ : α y₀) : singletonConfig y₀ b₀ y₀ = b₀ := by
  classical simp [singletonConfig]

/-- Observational backdoor adjustment sum $\sum_{\mathbf{z}} P(y_0 \mid x_0, \mathbf{z})
P(\mathbf{z})$ on a finite causal Bayesian network, computed purely from the joint probability
table `p`. -/
noncomputable def backdoorAdjustmentSum {U : Type*} [Fintype U] {α : U → Type*}
    [∀ v, Fintype (α v)] (p : (∀ v, α v) → ℝ) (x₀ : U) (a₀ : α x₀)
    (y₀ : U) (b₀ : α y₀) (Z : Set U) : ℝ := by
  classical
  exact ∑ z : (∀ w : Z, α w.1),
    ((∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
      (∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
      (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0)

/-- Evaluation equation for `backdoorAdjustmentSum`. -/
theorem backdoorAdjustmentSum_eq {U : Type*} [Fintype U] {α : U → Type*}
    [∀ v, Fintype (α v)] (p : (∀ v, α v) → ℝ) (x₀ : U) (a₀ : α x₀)
    (y₀ : U) (b₀ : α y₀) (Z : Set U) :
    backdoorAdjustmentSum p x₀ a₀ y₀ b₀ Z =
      by
        classical
        exact ∑ z : (∀ w : Z, α w.1),
          ((∑ ω : (∀ v, α v),
              if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
            (∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
            (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0) := by rfl

private lemma fintype_sum_eq {β : Type*} (i₁ i₂ : Fintype β) (f : β → ℝ) :
    @Finset.sum β ℝ _ (@Finset.univ β i₁) f = @Finset.sum β ℝ _ (@Finset.univ β i₂) f :=
  congrArg (fun i ↦ @Finset.sum β ℝ _ (@Finset.univ β i) f) (Subsingleton.elim i₁ i₂)

private lemma backdoorAdjustmentSum_eq_backdoor_of_notMem {U : Type*} [Fintype U] {α : U → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph U} (hD : D.IsAcyclic)
    {K : ∀ v : U, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (hpos : ∀ ω, 0 < bayesianJointDist D K ω)
    {x₀ y₀ : U} (hne : x₀ ≠ y₀) {Z : Set U} (hbd : D.IsBackDoorSet {x₀} {y₀} Z)
    (hyZ : y₀ ∉ Z) (a₀ : α x₀) (b₀ : α y₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (singletonConfig y₀ b₀) =
      backdoorAdjustmentSum (bayesianJointDist D K) x₀ a₀ y₀ b₀ Z := by
  classical
  have hxZ : x₀ ∉ Z := fun hx ↦ hbd.1.le_bot ⟨hx, ⟨x₀, rfl, .refl⟩⟩
  rw [backdoor_adjustment hD hK hpos hne hbd hyZ a₀ b₀
      (y_cfg := singletonConfig y₀ b₀) (singletonConfig_self y₀ b₀),
    backdoorAdjustmentSum_eq]
  refine (fintype_sum_eq _ Pi.instFintype _).trans ?_
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  let p := bayesianJointDist D K
  let c := backdoorConfig x₀ a₀ y₀ b₀ Z z
  have h1 : cylinderMarginal p (insert y₀ (insert x₀ Z)) c =
      ∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
    rw [cylinderMarginal_eq_sum]
    refine (fintype_sum_eq _ Pi.instFintype _).trans (Finset.sum_congr rfl fun ω _ ↦ ?_)
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp only [Set.mem_insert_iff, forall_eq_or_imp, c,
      backdoorConfig_self_right x₀ a₀ hne.symm b₀ Z z, backdoorConfig_self_left]
    constructor
    · rintro ⟨hy, hx, hZ⟩
      exact ⟨hx, hy, fun w ↦ (hZ w.1 w.2).trans
        (backdoorConfig_mem x₀ a₀ y₀ b₀ z w (fun h ↦ hxZ (h ▸ w.2)) (fun h ↦ hyZ (h ▸ w.2)))⟩
    · rintro ⟨hx, hy, hZ⟩
      refine ⟨hy, hx, fun v hv ↦ (hZ ⟨v, hv⟩).trans ?_⟩
      exact (backdoorConfig_mem x₀ a₀ y₀ b₀ z ⟨v, hv⟩ (fun h ↦ hxZ (h ▸ hv))
        (fun h ↦ hyZ (h ▸ hv))).symm
  have h2 : cylinderMarginal p (insert x₀ Z) c =
      ∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
    rw [cylinderMarginal_eq_sum]
    refine (fintype_sum_eq _ Pi.instFintype _).trans (Finset.sum_congr rfl fun ω _ ↦ ?_)
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp only [Set.mem_insert_iff, forall_eq_or_imp, c, backdoorConfig_self_left]
    constructor
    · rintro ⟨hx, hZ⟩
      exact ⟨hx, fun w ↦ (hZ w.1 w.2).trans
        (backdoorConfig_mem x₀ a₀ y₀ b₀ z w (fun h ↦ hxZ (h ▸ w.2)) (fun h ↦ hyZ (h ▸ w.2)))⟩
    · rintro ⟨hx, hZ⟩
      refine ⟨hx, fun v hv ↦ (hZ ⟨v, hv⟩).trans ?_⟩
      exact (backdoorConfig_mem x₀ a₀ y₀ b₀ z ⟨v, hv⟩ (fun h ↦ hxZ (h ▸ hv))
        (fun h ↦ hyZ (h ▸ hv))).symm
  have h3 : cylinderMarginal p Z c =
      ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0 := by
    rw [cylinderMarginal_eq_sum]
    refine (fintype_sum_eq _ Pi.instFintype _).trans (Finset.sum_congr rfl fun ω _ ↦ ?_)
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    constructor
    · intro hZ w
      exact (hZ w.1 w.2).trans
        (backdoorConfig_mem x₀ a₀ y₀ b₀ z w (fun h ↦ hxZ (h ▸ w.2)) (fun h ↦ hyZ (h ▸ w.2)))
    · intro hZ v hv
      exact (hZ ⟨v, hv⟩).trans
        (backdoorConfig_mem x₀ a₀ y₀ b₀ z ⟨v, hv⟩ (fun h ↦ hxZ (h ▸ hv))
          (fun h ↦ hyZ (h ▸ hv))).symm
  rw [h1, h2, h3]

private lemma backdoorAdjustmentSum_eq_of_mem {U : Type*} [Fintype U] {α : U → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph U} (hD : D.IsAcyclic)
    {K : ∀ v : U, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (hpos : ∀ ω, 0 < bayesianJointDist D K ω)
    {x₀ y₀ : U} {Z : Set U} (hxZ : x₀ ∉ Z) (hyZ : y₀ ∈ Z)
    (hy_ndesc : y₀ ∉ D.descendantSet {x₀}) (a₀ : α x₀) (b₀ : α y₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (singletonConfig y₀ b₀) =
      backdoorAdjustmentSum (bayesianJointDist D K) x₀ a₀ y₀ b₀ Z := by
  classical
  let p := bayesianJointDist D K
  rw [nonAncestor_interventional_eq hD hK hy_ndesc a₀ (singletonConfig y₀ b₀),
    backdoorAdjustmentSum_eq]
  have hterm : ∀ z : (∀ w : Z, α w.1),
      ((∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
        (∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
        (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0) =
        if z ⟨y₀, hyZ⟩ = b₀ then ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0
        else 0 := by
    intro z
    let ω₀ : ∀ v : U, α v := fun v ↦
      if hx : v = x₀ then hx ▸ a₀
      else if hz : v ∈ Z then z ⟨v, hz⟩
      else Classical.arbitrary (α v)
    have hω₀_x : ω₀ x₀ = a₀ := by simp [ω₀]
    have hω₀_Z : ∀ w : Z, ω₀ w.1 = z w := fun w ↦ by
      have hwx : w.1 ≠ x₀ := fun h ↦ hxZ (h ▸ w.2)
      simp [ω₀, hwx, w.2]
    have hden_pos : 0 < ∑ ω : (∀ v, α v),
        if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
      refine Finset.sum_pos' (fun ω _ ↦ by split_ifs; exacts [(hpos ω).le, le_rfl])
        ⟨ω₀, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left ⟨hω₀_x, hω₀_Z⟩]
      exact hpos ω₀
    by_cases hzb : z ⟨y₀, hyZ⟩ = b₀
    · rw [ite_eq_left hzb]
      have hnum : (∑ ω : (∀ v, α v),
            if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) =
          ∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
        refine Finset.sum_congr rfl fun ω _ ↦
          ite_congr (propext ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
        exact (h.2 ⟨y₀, hyZ⟩).trans hzb
      rw [hnum, div_self hden_pos.ne', one_mul]
    · rw [ite_eq_right hzb]
      have hnum : (∑ ω : (∀ v, α v),
            if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hzb ((h.2.2 ⟨y₀, hyZ⟩).symm.trans h.2.1)).elim
      rw [hnum, zero_div, zero_mul]
  have hsum : (∑ z : (∀ w : Z, α w.1),
        ((∑ ω : (∀ v, α v),
            if ω x₀ = a₀ ∧ ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
          (∑ ω : (∀ v, α v), if ω x₀ = a₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
          (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0)) =
      ∑ z : (∀ w : Z, α w.1),
        if z ⟨y₀, hyZ⟩ = b₀ then ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0
        else 0 :=
    (fintype_sum_eq _ Pi.instFintype _).trans (Finset.sum_congr rfl fun z _ ↦ hterm z)
  rw [hsum, cylinderMarginal_eq_sum]
  have hswap : (∑ z : (∀ w : Z, α w.1),
        if z ⟨y₀, hyZ⟩ = b₀ then ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0
        else 0) =
      ∑ ω : (∀ v, α v), ∑ z : (∀ w : Z, α w.1),
        if z ⟨y₀, hyZ⟩ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzb : z ⟨y₀, hyZ⟩ = b₀ <;> simp [hzb]
  rw [hswap]
  refine (fintype_sum_eq _ Pi.instFintype _).trans (Finset.sum_congr rfl fun ω _ ↦ ?_)
  rw [Finset.sum_eq_single (fun w : Z ↦ ω w.1)]
  · have h_lhs : (∀ v ∈ ({y₀} : Set U), ω v = singletonConfig y₀ b₀ v) ↔ ω y₀ = b₀ := by simp
    have h_rhs : (ω y₀ = b₀ ∧ ∀ w : Z, ω w.1 = ω w.1) ↔ ω y₀ = b₀ :=
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ rfl⟩⟩
    exact ite_congr (propext (h_lhs.trans h_rhs.symm)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro z _ hne
    exact ite_eq_right_iff.mpr fun h ↦ (hne (funext fun w ↦ (h.2 w).symm)).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Unconditional finite causal Bayesian network backdoor adjustment identity: whenever `Z`
satisfies `D.IsBackDoorSet {x₀} {y₀} Z` (whether `y₀ ∈ Z` or `y₀ ∉ Z`), the interventional
marginal under `do(x₀ := a₀)` equals `backdoorAdjustmentSum`. -/
theorem interventional_eq_backdoorAdjustmentSum_of_isBackDoorSet
    {U : Type*} [Fintype U] {α : U → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph U} (hD : D.IsAcyclic)
    {K : ∀ v : U, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (hpos : ∀ ω, 0 < bayesianJointDist D K ω)
    {x₀ y₀ : U} (hne : x₀ ≠ y₀) {Z : Set U} (hbd : D.IsBackDoorSet {x₀} {y₀} Z)
    (a₀ : α x₀) (b₀ : α y₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (singletonConfig y₀ b₀) =
      backdoorAdjustmentSum (bayesianJointDist D K) x₀ a₀ y₀ b₀ Z := by
  classical
  by_cases hyZ : y₀ ∈ Z
  · have hxZ : x₀ ∉ Z := fun hx ↦ hbd.1.le_bot ⟨hx, ⟨x₀, rfl, .refl⟩⟩
    have hy_ndesc : y₀ ∉ D.descendantSet {x₀} := fun hyd ↦ hbd.1.le_bot ⟨hyZ, hyd⟩
    exact backdoorAdjustmentSum_eq_of_mem hD hK hpos hxZ hyZ hy_ndesc a₀ b₀
  · exact backdoorAdjustmentSum_eq_backdoor_of_notMem hD hK hpos hne hbd hyZ a₀ b₀

end FiniteAdjustmentFormula

section CandidateSetup

universe u

variable {V : Type*}

/-- **Identifiability of total effects** over a candidate FTCG class `P_cand`: there exists a
finite observed window `R` containing `(x, t - γ)` and `(y, t)` such that on every finite window
`S ⊇ R` and positive assignment `a₀, b₀`, a single do-free functional `Φ` of the observational
joint distribution computes `P(y_t = b₀ | do(x_{t-γ} = a₀))` uniformly for every candidate FTCG
`Gf` satisfying `P_cand Gf` and every positive causal Bayesian network `K` on
`Gf.graph.induce S`. -/
def IsDoFreeIdentifiable (P_cand : FTCG V → Prop) (x y : V) (t : ℤ) (γ : ℕ) : Prop :=
  ∃ R : Finset (V × ℤ), (x, t - (γ : ℤ)) ∈ R ∧ (y, t) ∈ R ∧
    ∀ (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
      (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ)), R ⊆ S →
      ∃ Φ : ((∀ s : S, α s.1.1) → ℝ) → ℝ,
        ∀ (Gf : FTCG V), P_cand Gf →
          ∀ (K : ∀ s : S,
              (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) →
                α s.1.1 → ℝ),
            IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
              (Gf.graph.induce (S : Set (V × ℤ))) K →
            (∀ ω, 0 < bayesianJointDist (α := fun s : S ↦ α s.1.1)
              (Gf.graph.induce (S : Set (V × ℤ))) K ω) →
            ∀ (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S),
              cylinderMarginal
                (interventionalJointDist (α := fun s : S ↦ α s.1.1)
                  (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
                {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
                Φ (bayesianJointDist (α := fun s : S ↦ α s.1.1)
                  (Gf.graph.induce (S : Set (V × ℤ))) K)

/-- Definitional unfolding of `IsDoFreeIdentifiable`. -/
theorem isDoFreeIdentifiable_def (P_cand : FTCG V → Prop) (x y : V) (t : ℤ) (γ : ℕ) :
    IsDoFreeIdentifiable.{u} P_cand x y t γ =
      (∃ R : Finset (V × ℤ), (x, t - (γ : ℤ)) ∈ R ∧ (y, t) ∈ R ∧
        ∀ (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
          (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ)), R ⊆ S →
          ∃ Φ : ((∀ s : S, α s.1.1) → ℝ) → ℝ,
            ∀ (Gf : FTCG V), P_cand Gf →
              ∀ (K : ∀ s : S,
                  (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) →
                    α s.1.1 → ℝ),
                IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
                  (Gf.graph.induce (S : Set (V × ℤ))) K →
                (∀ ω, 0 < bayesianJointDist (α := fun s : S ↦ α s.1.1)
                  (Gf.graph.induce (S : Set (V × ℤ))) K ω) →
                ∀ (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S),
                  cylinderMarginal
                    (interventionalJointDist (α := fun s : S ↦ α s.1.1)
                      (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
                    {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
                    Φ (bayesianJointDist (α := fun s : S ↦ α s.1.1)
                      (Gf.graph.induce (S : Set (V × ℤ))) K)) := by rfl

/-- A finite set `Z : Finset (V × ℤ)` is a **valid adjustment set** over all candidate FTCGs
`P_cand` relative to `(x_{t-γ}, y_t)` if `backdoorAdjustmentSum` matches the interventional
marginal on every finite window `S` containing `Z ∪ {(x, t - γ), (y, t)}`. -/
def IsValidAdjustmentSetOver (P_cand : FTCG V → Prop)
    (x y : V) (t : ℤ) (γ : ℕ) (Z : Finset (V × ℤ)) : Prop :=
  ∀ (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ)),
    (x, t - (γ : ℤ)) ∈ S → (y, t) ∈ S → (Z : Set (V × ℤ)) ⊆ S →
    ∀ (Gf : FTCG V), P_cand Gf →
      ∀ (K : ∀ s : S,
          (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) →
            α s.1.1 → ℝ),
        IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
          (Gf.graph.induce (S : Set (V × ℤ))) K →
        (∀ ω, 0 < bayesianJointDist (α := fun s : S ↦ α s.1.1)
          (Gf.graph.induce (S : Set (V × ℤ))) K ω) →
        ∀ (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S),
          cylinderMarginal
            (interventionalJointDist (α := fun s : S ↦ α s.1.1)
              (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
            {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
            backdoorAdjustmentSum
              (bayesianJointDist (α := fun s : S ↦ α s.1.1) (Gf.graph.induce (S : Set (V × ℤ))) K)
              ⟨(x, t - (γ : ℤ)), hxS⟩ a₀ ⟨(y, t), hyS⟩ b₀
              (Subtype.val ⁻¹' (Z : Set (V × ℤ)))

/-- Definitional unfolding of `IsValidAdjustmentSetOver`. -/
theorem isValidAdjustmentSetOver_def (P_cand : FTCG V → Prop)
    (x y : V) (t : ℤ) (γ : ℕ) (Z : Finset (V × ℤ)) :
    IsValidAdjustmentSetOver.{u} P_cand x y t γ Z =
      (∀ (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
        (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ)),
        (x, t - (γ : ℤ)) ∈ S → (y, t) ∈ S → (Z : Set (V × ℤ)) ⊆ S →
        ∀ (Gf : FTCG V), P_cand Gf →
          ∀ (K : ∀ s : S,
              (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) →
                α s.1.1 → ℝ),
            IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
              (Gf.graph.induce (S : Set (V × ℤ))) K →
            (∀ ω, 0 < bayesianJointDist (α := fun s : S ↦ α s.1.1)
              (Gf.graph.induce (S : Set (V × ℤ))) K ω) →
            ∀ (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S),
              cylinderMarginal
                (interventionalJointDist (α := fun s : S ↦ α s.1.1)
                  (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
                {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
                backdoorAdjustmentSum
                  (bayesianJointDist (α := fun s : S ↦ α s.1.1)
                    (Gf.graph.induce (S : Set (V × ℤ))) K)
                  ⟨(x, t - (γ : ℤ)), hxS⟩ a₀ ⟨(y, t), hyS⟩ b₀
                  (Subtype.val ⁻¹' (Z : Set (V × ℤ)))) := by rfl

/-- Any valid adjustment set `Z : Finset (V × ℤ)` over `P_cand` yields do-free identifiability. -/
theorem isDoFreeIdentifiable_of_isValidAdjustmentSetOver {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ} {Z : Finset (V × ℤ)}
    (hval : IsValidAdjustmentSetOver.{u} P_cand x y t γ Z) :
    IsDoFreeIdentifiable.{u} P_cand x y t γ := by
  classical
  refine ⟨insert (x, t - (γ : ℤ)) (insert (y, t) Z), Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun α _ _ a₀ b₀ S hRS ↦ ?_⟩
  have hxS : (x, t - (γ : ℤ)) ∈ S := hRS (Finset.mem_insert_self _ _)
  have hyS : (y, t) ∈ S := hRS (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hZS : (Z : Set (V × ℤ)) ⊆ S := fun z hz ↦
    hRS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
  refine ⟨fun p ↦ backdoorAdjustmentSum p ⟨(x, t - (γ : ℤ)), hxS⟩ a₀ ⟨(y, t), hyS⟩ b₀
      (Subtype.val ⁻¹' (Z : Set (V × ℤ))), ?_⟩
  intro Gf hGf K hK hpos hxS' hyS'
  exact hval α a₀ b₀ S hxS hyS hZS Gf hGf K hK hpos hxS' hyS'

/-- **Backdoor criterion over all candidate FTCGs**: `Z` satisfies
`Gf.graph.IsBackDoorSet {(x, t - γ)} {(y, t)} Z` for every candidate FTCG `Gf` (`P_cand Gf`). -/
def IsBackdoorOverCandidates (P_cand : FTCG V → Prop) (x y : V) (t : ℤ) (γ : ℕ)
    (Z : Set (V × ℤ)) : Prop :=
  ∀ Gf : FTCG V, P_cand Gf → Gf.graph.IsBackDoorSet {(x, t - (γ : ℤ))} {(y, t)} Z

/-- Definitional unfolding of `IsBackdoorOverCandidates`. -/
theorem isBackdoorOverCandidates_def (P_cand : FTCG V → Prop) (x y : V) (t : ℤ) (γ : ℕ)
    (Z : Set (V × ℤ)) :
    IsBackdoorOverCandidates P_cand x y t γ Z =
      ∀ Gf : FTCG V, P_cand Gf → Gf.graph.IsBackDoorSet {(x, t - (γ : ℤ))} {(y, t)} Z := by rfl

/-- Characterization of `IsBackdoorOverCandidates`. -/
@[simp, grind =] theorem isBackdoorOverCandidates_iff {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ} {Z : Set (V × ℤ)} :
    IsBackdoorOverCandidates P_cand x y t γ Z ↔
      ∀ Gf : FTCG V, P_cand Gf → Gf.graph.IsBackDoorSet {(x, t - (γ : ℤ))} {(y, t)} Z := .rfl

private lemma reflTransGen_induce_val {U : Type*} {D : Digraph U} {S : Set U} {a b : S}
    (h : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)

/-- **Non-descendant interventional invariance**: if `(y, t)` is not a descendant of `(x, t - γ)` in
any candidate FTCG, then `P(y_t = b₀ | do(x_{t-γ} = a₀)) = P(y_t = b₀)` on every finite window and
positive causal Bayesian network. -/
theorem interventional_eq_observational_of_forall_nonDescendant {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ}
    (hnd : ∀ Gf : FTCG V, P_cand Gf → (y, t) ∉ Gf.graph.descendantSet {(x, t - (γ : ℤ))})
    (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ))
    (Gf : FTCG V) (hGf : P_cand Gf)
    (K : ∀ s : S,
        (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) → α s.1.1 → ℝ)
    (hK : IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
      (Gf.graph.induce (S : Set (V × ℤ))) K)
    (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S) :
    cylinderMarginal
        (interventionalJointDist (α := fun s : S ↦ α s.1.1)
          (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
      cylinderMarginal
        (bayesianJointDist (α := fun s : S ↦ α s.1.1) (Gf.graph.induce (S : Set (V × ℤ))) K)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) := by
  have hy_nd_S : (⟨(y, t), hyS⟩ : S) ∉
      (Gf.graph.induce (S : Set (V × ℤ))).descendantSet {⟨(x, t - (γ : ℤ)), hxS⟩} := by
    rintro ⟨z, hz, hxz⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    exact hnd Gf hGf ⟨(x, t - (γ : ℤ)), rfl, reflTransGen_induce_val hxz⟩
  exact nonAncestor_interventional_eq (Gf.acyclic.induce _) hK hy_nd_S a₀
    (singletonConfig ⟨(y, t), hyS⟩ b₀)

/-- If `(y, t)` is not a descendant of `(x, t - γ)` in any candidate FTCG, the total effect is
do-free identifiable (`P(y_t | do(x_{t-γ})) = P(y_t)`). -/
theorem nonDescendant_isDoFreeIdentifiable {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ}
    (hnd : ∀ Gf : FTCG V, P_cand Gf → (y, t) ∉ Gf.graph.descendantSet {(x, t - (γ : ℤ))}) :
    IsDoFreeIdentifiable.{u} P_cand x y t γ := by
  classical
  refine ⟨{(x, t - (γ : ℤ)), (y, t)}, by simp, by simp, fun α _ _ a₀ b₀ S hRS ↦ ?_⟩
  have hyS : (y, t) ∈ S := hRS (by simp)
  refine ⟨fun p ↦ cylinderMarginal p {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀), ?_⟩
  intro Gf hGf K hK _ hxS' hyS'
  have hcfg : ∀ p : (∀ s : S, α s.1.1) → ℝ,
      cylinderMarginal p {⟨(y, t), hyS'⟩} (singletonConfig ⟨(y, t), hyS'⟩ b₀) =
        cylinderMarginal p {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) := by
    intro p; exact dependsOn_cylinderMarginal p {⟨(y, t), hyS⟩} (fun v hv ↦ by
      rw [Set.mem_singleton_iff.mp hv])
  rw [← hcfg]
  exact interventional_eq_observational_of_forall_nonDescendant hnd α a₀ b₀ S Gf hGf K hK hxS' hyS'

/-- **Soundness of the backdoor criterion over all candidate FTCGs**: if
`Z : Finset (V × ℤ)` satisfies `IsBackdoorOverCandidates P_cand x y t γ (Z : Set (V × ℤ))` and
`(x, t - γ) ≠ (y, t)` (in particular whenever `x ≠ y`), then `Z` is a valid adjustment set for
`backdoorAdjustmentSum` across all candidate FTCGs and the total effect is do-free
identifiable. -/
theorem backdoor_over_candidates_sound {P_cand : FTCG V → Prop}
    {x y : V} {t : ℤ} {γ : ℕ} {Z : Finset (V × ℤ)}
    (hne : (x, t - (γ : ℤ)) ≠ (y, t))
    (hbd : IsBackdoorOverCandidates P_cand x y t γ (Z : Set (V × ℤ))) :
    IsValidAdjustmentSetOver.{u} P_cand x y t γ Z ∧ IsDoFreeIdentifiable.{u} P_cand x y t γ := by
  have hval : IsValidAdjustmentSetOver.{u} P_cand x y t γ Z := by
    intro α _ _ a₀ b₀ S _ _ _ Gf hGf K hK hpos hxS hyS
    have hbd_S : (Gf.graph.induce (S : Set (V × ℤ))).IsBackDoorSet
        {⟨(x, t - (γ : ℤ)), hxS⟩} {⟨(y, t), hyS⟩} (Subtype.val ⁻¹' (Z : Set (V × ℤ))) := by
      have hsub := Digraph.IsBackDoorSet.induce (S := (S : Set (V × ℤ))) (hbd Gf hGf)
      have hX : (Subtype.val ⁻¹' ({(x, t - (γ : ℤ))} : Set (V × ℤ)) : Set S) =
          {⟨(x, t - (γ : ℤ)), hxS⟩} := by ext s; simp [Subtype.ext_iff]
      have hY : (Subtype.val ⁻¹' ({(y, t)} : Set (V × ℤ)) : Set S) = {⟨(y, t), hyS⟩} := by
        ext s; simp [Subtype.ext_iff]
      convert hsub using 1 <;> [exact hX.symm; exact hY.symm]
    have hneS : (⟨(x, t - (γ : ℤ)), hxS⟩ : S) ≠ ⟨(y, t), hyS⟩ := by
      intro h; exact hne (congrArg Subtype.val h)
    exact interventional_eq_backdoorAdjustmentSum_of_isBackDoorSet
      (Gf.acyclic.induce _) hK hpos hneS hbd_S a₀ b₀
  exact ⟨hval, isDoFreeIdentifiable_of_isValidAdjustmentSetOver hval⟩

end CandidateSetup

section Witness

/-- Non-vacuity witness on `exampleTwoSeriesFTCG`: on `exampleTwoSeriesFTCG`, `(1, 0)` has only
parent `(0, 0)` (`(1, t - 1) → (0, t)` is a parent of `(0, 0)`, not into `(1, 0)`), so `∅`
satisfies `IsBackdoorOverCandidates` for `(0, 0)` to `(1, 0)` on the singleton candidate class and
yields valid adjustment and do-free identifiability. -/
theorem exampleTwoSeriesFTCG_backdoor_witness :
    IsBackdoorOverCandidates (fun G ↦ G = exampleTwoSeriesFTCG) 0 1 0 0 ∅ ∧
      IsValidAdjustmentSetOver.{0} (fun G ↦ G = exampleTwoSeriesFTCG) 0 1 0 0 ∅ ∧
      IsDoFreeIdentifiable.{0} (fun G ↦ G = exampleTwoSeriesFTCG) 0 1 0 0 := by
  have hbd : IsBackdoorOverCandidates (fun G ↦ G = exampleTwoSeriesFTCG) 0 1 0 0 ∅ := by
    rintro G rfl
    refine ⟨by simp, ?_⟩
    rintro ⟨a, ha, b, hb, w, hw⟩
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    have hrev : (w.reverse).IsActive ∅ := hw.reverse
    have hfwd_reach : ∀ {u m v : Fin 2 × ℤ}
        (h : (exampleTwoSeriesFTCG.graph.deleteOutEdges {(0, 0)}).Adj u m)
        (rest : Digraph.SignedWalk (exampleTwoSeriesFTCG.graph.deleteOutEdges {(0, 0)}) m v),
        (Digraph.SignedWalk.consFwd h rest).IsActive ∅ →
        ReflTransGen exampleTwoSeriesFTCG.graph.Adj m v := by
      intro u m v h rest
      induction rest generalizing u with
      | nil => intro _; exact .refl
      | consFwd h₂ r₂ ih =>
        intro hr; exact .head h₂.2 (ih h₂ hr.2)
      | consBwd h₂ r₂ =>
        intro hr; simp at hr
    cases hrev_eq : w.reverse with
    | consFwd h rest =>
      have hreach := hfwd_reach h rest (hrev_eq ▸ hrev)
      rcases (exampleTwoSeriesFTCG_adj _ _).mp h.2 with ⟨h1, _⟩ | ⟨_, h0, htime⟩
      · exact absurd h1 (by decide)
      · exact absurd (exampleTwoSeriesFTCG.reachable_temporal hreach) (by omega)
    | consBwd h _ =>
      have hne : _ ∉ ({(0, 0)} : Set (Fin 2 × ℤ)) := h.1
      rcases (exampleTwoSeriesFTCG_adj _ (1, 0)).mp h.2 with ⟨hx0, _, ht0⟩ | ⟨_, h01, _⟩
      · exact hne (Prod.ext hx0 ht0)
      · exact absurd h01 (by decide)
  obtain ⟨hval, hid⟩ := backdoor_over_candidates_sound
    (P_cand := fun G ↦ G = exampleTwoSeriesFTCG) (x := 0) (y := 1) (t := 0) (γ := 0)
    (Z := (∅ : Finset (Fin 2 × ℤ))) (by decide) (by simpa using hbd)
  exact ⟨hbd, hval, hid⟩

end Witness

end Papers.arxiv_2310_14691
