module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Ruikun Zhou, Haocheng
   Chang, Jun Liu, "Harmonic Control Lyapunov Barrier Functions for Constrained Optimal Control
   with Reach-Avoid Specifications", arXiv:2310.02869 (v2), https://arxiv.org/abs/2310.02869.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02869.CLBF
public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.Topology.UrysohnsLemma

/-!
# Harmonic Control Lyapunov Barrier Functions: Maximum Principle and Existence/Uniqueness

Section 3 (Definition `def:harmonicclbf`, Theorem 4, and Proposition 1) of Amartya Mukherjee,
Ruikun Zhou, Haocheng Chang, and Jun Liu, *Harmonic Control Lyapunov Barrier Functions for
Constrained Optimal Control with Reach-Avoid Specifications* (`arXiv:2310.02869v2`).

## Main declarations

* `Papers.arxiv_2310_02869.IsHarmonicCLBFWith`,
  `Papers.arxiv_2310_02869.IsHarmonicCLBF`: Dirichlet boundary-value characterization of a
  harmonic CLBF (`def:harmonicclbf`) with barrier level $c > 0$.
* `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.bounds_on_closure_safeInterior`:
  $0 \le V(s) \le c$ on $\overline{\mathcal{S}_{\mathrm{safe}}^{\circ}}$ by the weak maximum and
  minimum principles.
* `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.strict_bounds_on_safeInterior`:
  $0 < V(s) < c$ on every open safe component whose boundary meets both
  $\overline{\mathcal{S}_{\mathrm{goal}}}$ and
  $\partial\mathcal{S} \cup \mathcal{S}_{\mathrm{unsafe}}$.
* `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.satisfies_clbf_properties_one_to_four`:
  repaired statement of Theorem 4 showing that a harmonic CLBF satisfies conditions (1)--(4) of
  Definition `def:clbf` (with strict positivity on
  $\mathcal{S} \setminus \overline{\mathcal{S}_{\mathrm{goal}}}$).
* `Papers.arxiv_2310_02869.IsHarmonicCLBFWith.eqOn_state_of_isHarmonicCLBFWith`:
  uniqueness of a harmonic CLBF for a fixed barrier level $c > 0$ (Proposition 1, uniqueness).
* `Papers.arxiv_2310_02869.exists_isHarmonicCLBFWith_of_isBarrier`,
  `Papers.arxiv_2310_02869.exists_isHarmonicCLBFWith_of_exterior_sphere`:
  Perron-method construction proving existence of a harmonic CLBF on regular reach-avoid domains
  (Proposition 1, existence).

## Source correspondence

- `root.tex` `def:harmonicclbf` (lines 179-188): `IsHarmonicCLBFWith`, `IsHarmonicCLBF`.
- `root.tex` Theorem 4 (lines 191-199): `IsHarmonicCLBFWith.strict_bounds_on_safeInterior`,
  `IsHarmonicCLBFWith.satisfies_clbf_properties_one_to_four`.
- `root.tex` Proposition 1 (lines 200-213):
  `IsHarmonicCLBFWith.eqOn_state_of_isHarmonicCLBFWith`,
  `exists_isHarmonicCLBFWith_of_isBarrier`, `exists_isHarmonicCLBFWith_of_exterior_sphere`.
-/

public section

namespace Papers.arxiv_2310_02869

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace

section HarmonicCLBFDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Harmonic Control Lyapunov Barrier Function (`def:harmonicclbf`) with barrier level `c > 0`:
`V` is continuous on `S`, harmonic on the open safe interior `safeInterior S SGoal SUnsafe`,
vanishes on `closure SGoal`, and equals `c` on `frontier S ∪ SUnsafe`. -/
structure IsHarmonicCLBFWith (S SGoal SUnsafe : Set E) (V : E → ℝ) (c : ℝ) : Prop where
  /-- Barrier level `c` is positive. -/
  c_pos : 0 < c
  /-- `V` is continuous on the admissible state domain `S`. -/
  continuousOn_state : ContinuousOn V S
  /-- `V` satisfies Laplace's equation on the open safe interior. -/
  harmonicOnNhd_safeInterior : HarmonicOnNhd V (safeInterior S SGoal SUnsafe)
  /-- `V` vanishes on the closure of the goal set. -/
  eq_zero_closure_goal : EqOn V 0 (closure SGoal)
  /-- `V` equals `c` on `frontier S ∪ SUnsafe`. -/
  eq_c_frontier_union_unsafe : EqOn V (Function.const E c) (frontier S ∪ SUnsafe)

/-- Harmonic Control Lyapunov Barrier Function (`def:harmonicclbf`) for some barrier level
`c > 0`. -/
@[expose] def IsHarmonicCLBF (S SGoal SUnsafe : Set E) (V : E → ℝ) : Prop :=
  ∃ c, IsHarmonicCLBFWith S SGoal SUnsafe V c

lemma isHarmonicCLBF_def (S SGoal SUnsafe : Set E) (V : E → ℝ) :
    IsHarmonicCLBF S SGoal SUnsafe V ↔ ∃ c, IsHarmonicCLBFWith S SGoal SUnsafe V c :=
  Iff.rfl

lemma IsHarmonicCLBFWith.to_isHarmonicCLBF {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) : IsHarmonicCLBF S SGoal SUnsafe V :=
  ⟨c, h⟩

lemma IsHarmonicCLBFWith.eq_zero_goal {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) {s : E} (hs : s ∈ SGoal) : V s = 0 :=
  h.eq_zero_closure_goal (subset_closure hs)

lemma IsHarmonicCLBFWith.eq_c_unsafe {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) {s : E} (hs : s ∈ SUnsafe) : V s = c :=
  h.eq_c_frontier_union_unsafe (Or.inr hs)

lemma IsHarmonicCLBFWith.eq_c_frontier_state {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) {s : E} (hs : s ∈ frontier S) : V s = c :=
  h.eq_c_frontier_union_unsafe (Or.inl hs)

lemma IsHarmonicCLBFWith.disjoint_closure_goal_unsafe {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) : Disjoint (closure SGoal) SUnsafe := by
  refine Set.disjoint_left.mpr fun s hsG hsU ↦ ?_
  have h0 : V s = 0 := h.eq_zero_closure_goal hsG
  have hc : V s = c := h.eq_c_unsafe hsU
  linarith [h.c_pos]

lemma IsHarmonicCLBFWith.disjoint_closure_goal_frontier_state {S SGoal SUnsafe : Set E}
    {V : E → ℝ} {c : ℝ} (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) :
    Disjoint (closure SGoal) (frontier S) := by
  refine Set.disjoint_left.mpr fun s hsG hsF ↦ ?_
  have h0 : V s = 0 := h.eq_zero_closure_goal hsG
  have hc : V s = c := h.eq_c_frontier_state hsF
  linarith [h.c_pos]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma IsHarmonicCLBFWith.closure_safeInterior_subset_state
    {S SGoal SUnsafe : Set E} (hpart : IsReachAvoidPartition S SGoal SUnsafe) :
    closure (safeInterior S SGoal SUnsafe) ⊆ S :=
  closure_minimal
    ((safeInterior_subset_safeRegion S SGoal SUnsafe).trans
      (safeRegion_subset_state S SGoal SUnsafe))
    hpart.isClosed_state

lemma IsHarmonicCLBFWith.continuousOn_closure_safeInterior
    {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c) :
    ContinuousOn V (closure (safeInterior S SGoal SUnsafe)) :=
  h.continuousOn_state.mono (IsHarmonicCLBFWith.closure_safeInterior_subset_state hpart)

end HarmonicCLBFDef

section MaximumPrincipleProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Weak bounds on a harmonic CLBF**: on `closure (safeInterior S SGoal SUnsafe)`, every harmonic
CLBF satisfies `0 ≤ V s ≤ c`. -/
theorem IsHarmonicCLBFWith.bounds_on_closure_safeInterior
    {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    {s : E} (hs : s ∈ closure (safeInterior S SGoal SUnsafe)) :
    0 ≤ V s ∧ V s ≤ c := by
  have hfr : ∀ ⦃y⦄, y ∈ frontier (safeInterior S SGoal SUnsafe) → 0 ≤ V y ∧ V y ≤ c := by
    intro y hy
    rcases hpart.frontier_safeInterior_subset hy with hyG | hyFU
    · have h0 : V y = 0 := h.eq_zero_closure_goal hyG
      exact ⟨by linarith, by linarith [h.c_pos]⟩
    · have hc : V y = c := h.eq_c_frontier_union_unsafe hyFU
      exact ⟨by linarith [h.c_pos], by linarith⟩
  refine ⟨ge_of_harmonicOnNhd_ge_frontier hpart.isOpen_safeInterior hpart.isBounded_safeInterior
    (h.continuousOn_closure_safeInterior hpart) h.harmonicOnNhd_safeInterior
    (fun y hy ↦ (hfr hy).1) hs, ?_⟩
  exact le_of_harmonicOnNhd_le_frontier hpart.isOpen_safeInterior hpart.isBounded_safeInterior
    (h.continuousOn_closure_safeInterior hpart) h.harmonicOnNhd_safeInterior
    (fun y hy ↦ (hfr hy).2) hs

/-- **Strong interior strict bounds (Theorem 4 core)**: if every connected component of
`safeInterior S SGoal SUnsafe` has a frontier meeting both `closure SGoal` and
`frontier S ∪ SUnsafe`, then `0 < V s` and `V s < c` at every point
`s ∈ safeInterior S SGoal SUnsafe`. -/
theorem IsHarmonicCLBFWith.strict_bounds_on_safeInterior
    {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    (hmeetGoal : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        closure SGoal).Nonempty)
    (hmeetUnsafe : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        (frontier S ∪ SUnsafe)).Nonempty)
    {s : E} (hs : s ∈ safeInterior S SGoal SUnsafe) :
    0 < V s ∧ V s < c := by
  set Ω : Set E := safeInterior S SGoal SUnsafe
  set C : Set E := connectedComponentIn Ω s
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω s
  have hC_open : IsOpen C := hpart.isOpen_safeInterior.connectedComponentIn
  have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hsC : s ∈ C := mem_connectedComponentIn hs
  have hC_harm : HarmonicOnNhd V C := h.harmonicOnNhd_safeInterior.mono hC_sub
  have hcont_cl := h.continuousOn_closure_safeInterior hpart
  have hbounds : ∀ y ∈ C, 0 ≤ V y ∧ V y ≤ c := fun y hy ↦
    h.bounds_on_closure_safeInterior hpart (subset_closure (hC_sub hy))
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have heq0 : V s = 0 := le_antisymm hle (hbounds s hsC).1
    have hmin : IsMinOn V C s := fun y hy ↦ by
      rw [heq0]
      exact (hbounds y hy).1
    have hconst := strongMin_of_harmonicOnNhd hC_open hC_conn hC_harm hsC hmin
    rw [heq0] at hconst
    obtain ⟨z, hzfr, hzU⟩ := hmeetUnsafe s hs
    have hne : (𝓝[C] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzfr.1
    have hztend : Tendsto V (𝓝[C] z) (𝓝 (V z)) :=
      (hcont_cl z (closure_mono hC_sub hzfr.1)).mono_left
        (nhdsWithin_mono z (hC_sub.trans subset_closure))
    have hztend0 : Tendsto V (𝓝[C] z) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hconst hy).symm)
    have hVz0 : V z = 0 := tendsto_nhds_unique hztend hztend0
    have hVzc : V z = c := h.eq_c_frontier_union_unsafe hzU
    linarith [h.c_pos]
  · by_contra hge
    push Not at hge
    have heqc : V s = c := le_antisymm (hbounds s hsC).2 hge
    have hmax : IsMaxOn V C s := fun y hy ↦ by
      rw [heqc]
      exact (hbounds y hy).2
    have hconst := strongMax_of_harmonicOnNhd hC_open hC_conn hC_harm hsC hmax
    rw [heqc] at hconst
    obtain ⟨z, hzfr, hzG⟩ := hmeetGoal s hs
    have hne : (𝓝[C] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzfr.1
    have hztend : Tendsto V (𝓝[C] z) (𝓝 (V z)) :=
      (hcont_cl z (closure_mono hC_sub hzfr.1)).mono_left
        (nhdsWithin_mono z (hC_sub.trans subset_closure))
    have hztendc : Tendsto V (𝓝[C] z) (𝓝 c) :=
      tendsto_const_nhds.congr'
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hconst hy).symm)
    have hVzc : V z = c := tendsto_nhds_unique hztend hztendc
    have hVz0 : V z = 0 := h.eq_zero_closure_goal hzG
    linarith [h.c_pos]

/-- **Theorem 4 (`root.tex` lines 191--199)**: under a reach-avoid partition with
`frontier S ⊆ SUnsafe` and per-component boundary contact with both `closure SGoal` and `SUnsafe`,
every harmonic CLBF satisfies properties (1), (2) on `S \ closure SGoal`, (3), and (4) of
Definition `def:clbf`. -/
theorem IsHarmonicCLBFWith.satisfies_clbf_properties_one_to_four
    {S SGoal SUnsafe : Set E} {V : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hfr : frontier S ⊆ SUnsafe)
    (h : IsHarmonicCLBFWith S SGoal SUnsafe V c)
    (hmeetGoal : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        closure SGoal).Nonempty)
    (hmeetUnsafe : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩ SUnsafe).Nonempty) :
    (∀ s ∈ SGoal, V s = 0) ∧
    (∀ s ∈ S \ closure SGoal, 0 < V s) ∧
    (∀ s ∈ SUnsafe, c ≤ V s) ∧
    (∀ s ∈ S \ SUnsafe, V s < c) := by
  have hmeetFU : ∀ x ∈ safeInterior S SGoal SUnsafe,
      (frontier (connectedComponentIn (safeInterior S SGoal SUnsafe) x) ∩
        (frontier S ∪ SUnsafe)).Nonempty := fun x hx ↦
    let ⟨z, hz1, hz2⟩ := hmeetUnsafe x hx
    ⟨z, hz1, Or.inr hz2⟩
  refine ⟨fun s hs ↦ h.eq_zero_goal hs, ?_, fun s hs ↦ (h.eq_c_unsafe hs).ge, ?_⟩
  · intro s ⟨hsS, hsNotG⟩
    by_cases hsU : s ∈ SUnsafe
    · rw [h.eq_c_unsafe hsU]
      exact h.c_pos
    · have hsSafe : s ∈ safeInterior S SGoal SUnsafe := by
        rw [← IsReachAvoidPartition.safeRegion_eq_safeInterior hfr]
        exact mem_safeRegion.mpr ⟨hsS, hsNotG, hsU⟩
      exact (h.strict_bounds_on_safeInterior hpart hmeetGoal hmeetFU hsSafe).1
  · intro s ⟨hsS, hsNotU⟩
    by_cases hsG : s ∈ closure SGoal
    · rw [h.eq_zero_closure_goal hsG]
      exact h.c_pos
    · have hsSafe : s ∈ safeInterior S SGoal SUnsafe := by
        rw [← IsReachAvoidPartition.safeRegion_eq_safeInterior hfr]
        exact mem_safeRegion.mpr ⟨hsS, hsG, hsNotU⟩
      exact (h.strict_bounds_on_safeInterior hpart hmeetGoal hmeetFU hsSafe).2


end MaximumPrincipleProperties

section ExistenceAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Uniqueness of a harmonic CLBF (Proposition 1, uniqueness)**: for a fixed barrier level
`c > 0`, any two harmonic CLBFs `V₁` and `V₂` agree everywhere on `S`. -/
theorem IsHarmonicCLBFWith.eqOn_state_of_isHarmonicCLBFWith
    {S SGoal SUnsafe : Set E} {V₁ V₂ : E → ℝ} {c : ℝ}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (h₁ : IsHarmonicCLBFWith S SGoal SUnsafe V₁ c)
    (h₂ : IsHarmonicCLBFWith S SGoal SUnsafe V₂ c) :
    EqOn V₁ V₂ S := by
  have heq_cl : EqOn V₁ V₂ (closure (safeInterior S SGoal SUnsafe)) := by
    refine eqOn_closure_of_harmonicOnNhd_of_eqOn_frontier
      hpart.isOpen_safeInterior hpart.isBounded_safeInterior
      (h₁.continuousOn_closure_safeInterior hpart) (h₂.continuousOn_closure_safeInterior hpart)
      h₁.harmonicOnNhd_safeInterior h₂.harmonicOnNhd_safeInterior fun y hy ↦ ?_
    rcases hpart.frontier_safeInterior_subset hy with hyG | hyFU
    · rw [h₁.eq_zero_closure_goal hyG, h₂.eq_zero_closure_goal hyG]
    · rw [h₁.eq_c_frontier_union_unsafe hyFU, h₂.eq_c_frontier_union_unsafe hyFU]
  intro s hsS
  by_cases hsG : s ∈ closure SGoal
  · rw [h₁.eq_zero_closure_goal hsG, h₂.eq_zero_closure_goal hsG]
  · by_cases hsFU : s ∈ frontier S ∪ SUnsafe
    · rw [h₁.eq_c_frontier_union_unsafe hsFU, h₂.eq_c_frontier_union_unsafe hsFU]
    · have hsInt : s ∈ interior S := by
        by_contra hnot
        exact hsFU (Or.inl ⟨subset_closure hsS, hnot⟩)
      have hsSafe : s ∈ safeInterior S SGoal SUnsafe := by
        simp only [mem_safeInterior]
        exact ⟨hsInt, hsG, fun h ↦ hsFU (Or.inr h)⟩
      exact heq_cl (subset_closure hsSafe)

omit [Nontrivial E] in
/-- **Existence of a harmonic CLBF via Perron's barrier method (Proposition 1, existence)**:
if `IsReachAvoidPartition S SGoal SUnsafe`, `closure SGoal` is disjoint from
`frontier S ∪ SUnsafe`, and every point of `frontier (safeInterior S SGoal SUnsafe)` admits a
Perron barrier (`TauCeti.IsBarrier`), then for every `c > 0` there exists a harmonic CLBF `V`
with barrier level `c` (and continuous on all of `E`). -/
theorem exists_isHarmonicCLBFWith_of_isBarrier [MeasurableSpace E] [BorelSpace E]
    {S SGoal SUnsafe : Set E}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hdisj : Disjoint (closure SGoal) (frontier S ∪ SUnsafe))
    (hreg : ∀ ξ ∈ frontier (safeInterior S SGoal SUnsafe),
      ∃ w, TauCeti.IsBarrier (safeInterior S SGoal SUnsafe) ξ w)
    {c : ℝ} (hc : 0 < c) :
    ∃ V : E → ℝ, Continuous V ∧ IsHarmonicCLBFWith S SGoal SUnsafe V c := by
  have hclFU : IsClosed (frontier S ∪ SUnsafe) := isClosed_frontier.union hpart.isClosed_unsafe
  obtain ⟨φ, hφ0, hφ1, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure hclFU hdisj
  let g : E → ℝ := fun x ↦ c * φ x
  have hgcont : Continuous g := continuous_const.mul φ.continuous
  have hg0 : EqOn g 0 (closure SGoal) := fun x hx ↦ by
    simp [g, hφ0 hx]
  have hgc : EqOn g (Function.const E c) (frontier S ∪ SUnsafe) := fun x hx ↦ by
    simp [g, hφ1 hx]
  set Ω : Set E := safeInterior S SGoal SUnsafe
  have hΩ : IsOpen Ω := hpart.isOpen_safeInterior
  obtain ⟨u, huharm, hucont, hug⟩ :=
    TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier
      hΩ hpart.isBounded_safeInterior hreg hgcont.continuousOn
  classical
  let V : E → ℝ := fun x ↦ if x ∈ Ω then u x else g x
  have hV_eq_u : EqOn V u Ω := fun x hx ↦ ite_eq_left_of_eq_true _ _ (eq_true hx)
  have hV_eq_g_compl : ∀ x, x ∉ Ω → V x = g x := fun x hx ↦
    ite_eq_right_of_eq_false _ _ (eq_false hx)
  have hVcont : Continuous V := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · exact ((huharm x hxΩ).1.continuousAt).congr
        (by filter_upwards [hΩ.mem_nhds hxΩ] with y hy; exact (hV_eq_u hy).symm)
    · by_cases hxcl : x ∈ closure Ω
      · have hxfr : x ∈ frontier Ω := hΩ.frontier_eq ▸ ⟨hxcl, hxΩ⟩
        have hVx : V x = g x := hV_eq_g_compl x hxΩ
        have hux : u x = g x := hug hxfr
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ₁, hδ₁, huδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hucont x hxcl) ε hε
        obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.tendsto_nhds_nhds.mp hgcont.continuousAt ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
        by_cases hyΩ : y ∈ Ω
        · rw [hV_eq_u hyΩ, hVx, ← hux]
          exact huδ (subset_closure hyΩ) (lt_of_lt_of_le hy (min_le_left _ _))
        · rw [hV_eq_g_compl y hyΩ, hVx]
          exact hgδ (lt_of_lt_of_le hy (min_le_right _ _))
      · exact hgcont.continuousAt.congr
          (by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
            exact (hV_eq_g_compl y fun hyΩ ↦ hy (subset_closure hyΩ)).symm)
  have hVharm : HarmonicOnNhd V Ω := by
    intro x hx
    exact (harmonicAt_congr_nhds
      (by filter_upwards [hΩ.mem_nhds hx] with y hy; exact hV_eq_u hy)).mpr (huharm x hx)
  have hV0 : EqOn V 0 (closure SGoal) := fun x hx ↦ by
    have hxnot : x ∉ Ω := fun hxΩ ↦ (mem_safeInterior.mp hxΩ).2.1 hx
    rw [hV_eq_g_compl x hxnot, hg0 hx]
  have hVc : EqOn V (Function.const E c) (frontier S ∪ SUnsafe) := fun x hx ↦ by
    have hxnot : x ∉ Ω := by
      intro hxΩ
      rcases (hx : x ∈ frontier S ∪ SUnsafe) with hxF | hxU
      · exact hxF.2 (mem_safeInterior.mp hxΩ).1
      · exact (mem_safeInterior.mp hxΩ).2.2 hxU
    rw [hV_eq_g_compl x hxnot, hgc hx]
  exact ⟨V, hVcont, ⟨hc, hVcont.continuousOn, hVharm, hV0, hVc⟩⟩

/-- **Existence of a harmonic CLBF in `ℝⁿ` under the exterior sphere condition**:
specialization of `exists_isHarmonicCLBFWith_of_isBarrier` to `EuclideanSpace ℝ (Fin n)` when
`safeInterior S SGoal SUnsafe` satisfies the exterior sphere condition at every boundary point. -/
theorem exists_isHarmonicCLBFWith_of_exterior_sphere {n : ℕ} [NeZero n]
    {S SGoal SUnsafe : Set (EuclideanSpace ℝ (Fin n))}
    (hpart : IsReachAvoidPartition S SGoal SUnsafe)
    (hdisj : Disjoint (closure SGoal) (frontier S ∪ SUnsafe))
    (hext : ∀ ξ ∈ frontier (safeInterior S SGoal SUnsafe),
      ∃ y ≠ ξ, ∀ x ∈ closure (safeInterior S SGoal SUnsafe), x ≠ ξ → dist ξ y < dist x y)
    {c : ℝ} (hc : 0 < c) :
    ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous V ∧ IsHarmonicCLBFWith S SGoal SUnsafe V c := by
  refine exists_isHarmonicCLBFWith_of_isBarrier hpart hdisj (fun ξ hξ ↦ ?_) hc
  obtain ⟨y, hyξ, hy⟩ := hext ξ hξ
  rcases eq_or_ne n 2 with rfl | hn
  · exact ⟨_, TauCeti.isBarrier_log_norm_sub finrank_euclideanSpace_fin hyξ.symm hy⟩
  · exact ⟨_, TauCeti.isBarrier_newtonianKernel_sub hn hyξ.symm hy⟩

end ExistenceAndUniqueness

end Papers.arxiv_2310_02869

end
