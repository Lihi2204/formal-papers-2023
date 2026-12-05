module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.TightBinding
public import Papers.arxiv_2307_09500.TJModel.GroundState

import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Lattice Witnesses, Fig. 1(a)–(d), and Fig. 3 `SU(3)` Husimi Tree

This module constructs genuine domain witnesses and exact ground-state solutions illustrating the
single-subgraph and subgraph-tree theorems of Kim and Katsura (`arXiv:2307.09500v1`):

1. **Fig. 1(a)–(c) connectivity and single-subgraph witnesses**: proves the single-hole
   connectivity condition on `K_4` (`N = 3`), `K_5` (`N = 4`), and the 5-site cycle-plus-chord
   graph `fig1cGraph`, and verifies joint non-vacuity of `subgraph_ground_state_flavor_singlet`.
2. **Fig. 1(d) uniform `K_4` `SU(3)` Hubbard exact solution**: proves that the unique ground state
   on `K_4` (`t = 1`, `Vpot = 0`) is the uniform superposition `∑ i, |i, FS⟩` with energy
   `E₀ = -3`.
3. **Complete-block connectivity and Fig. 3 13-site `SU(3)` Husimi tree**: proves
   `blockHopStep_connected_of_complete` for any complete block, constructs the 13-site
   4-tetrahedron Husimi tree `fig3SubgraphTree : SubgraphTree fig3Graph 3`, verifies joint
   non-vacuity of `subgraphTree_ground_state_fsc` and `tjModel_subgraphTree_ground_state`, and
   derives the exact cubic equation `λ^3 - 4λ^2 - 2λ + 6 = 0` (`E₀ = -λ ∈ (-4.1326375, -4.1326374)`)
   identifying the Fig. 3 caption typographical error `-4.1326383`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Fig. 1(a)–(d), Fig. 3, Section , and Section
  .

## Formalization Notes

* Line 471 of `main.tex` (caption of Fig. 3) gives the ground-state
  energy as `-4.1326383` (in units of `t`), whereas the exact tight-binding Perron–Frobenius root
  `-λ` satisfies `λ^3 - 4λ^2 - 2λ + 6 = 0`, lying strictly in `(-4.1326375, -4.1326374)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section Fig1Examples

/-- **Fig. 1(a)**: `K_4` (`N = 3`) satisfies the single-hole connectivity condition. -/
theorem fig1a_K4_connectivity :
    SatisfiesConnectivityCondition (⊤ : SimpleGraph (Fin 4)) (OrderIso.refl (Fin 4)) :=
  satisfiesConnectivityCondition_top (N := 3) (by decide) (OrderIso.refl (Fin 4))

/-- **Fig. 1(b)**: `K_5` (`N = 4`) satisfies the single-hole connectivity condition. -/
theorem fig1b_K5_connectivity :
    SatisfiesConnectivityCondition (⊤ : SimpleGraph (Fin 5)) (OrderIso.refl (Fin 5)) :=
  satisfiesConnectivityCondition_top (N := 4) (by decide) (OrderIso.refl (Fin 5))

/-- **Fig. 1(c)** graph: 5-cycle `k — k + 1` on `Fin 5` augmented with a triangle chord `0 — 2`.
-/
@[expose] def fig1cGraph : SimpleGraph (Fin 5) where
  Adj i j := j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- **Fig. 1(c)**: `fig1cGraph` (`N = 4`) satisfies the single-hole connectivity condition. -/
theorem fig1c_cycleChord_connectivity :
    SatisfiesConnectivityCondition fig1cGraph (OrderIso.refl (Fin 5)) := by
  refine satisfiesConnectivityCondition_of_cycle_and_chord (N := 4) (by decide) ?_ ?_
  · intro k; change (k + 1 : Fin 5) = k + 1 ∨ _; exact Or.inl rfl
  · change (2 : Fin 5) = 0 + 1 ∨ (0 : Fin 5) = 2 + 1 ∨ ((0 : Fin 5) = 0 ∧ (2 : Fin 5) = 2) ∨ _
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Unit-hopping, zero-potential Hubbard parameters on `fig1cGraph`. -/
noncomputable def fig1cParams : HubbardParams fig1cGraph where
  t i j := @ite _ (fig1cGraph.Adj i j) (Classical.propDecidable _) 1 0
  t_symm i j := by
    by_cases h : fig1cGraph.Adj i j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  t_pos {i j} hij := by rw [ite_eq_left hij]; norm_num
  t_zero_of_not_adj {i j} hij := ite_eq_right hij
  Vpot _ := 0

/-- Joint non-vacuity of `subgraph_ground_state_flavor_singlet` on `fig1cGraph` (Fig. 1(c)). -/
theorem fig1c_ground_state_witness :
    ∃ A_sing : Fin 5 → ℝ, (∀ i, 0 < A_sing i) ∧
      (∑ i : Fin 5, A_sing i • flavorSingletState (N := 4) (OrderIso.refl (Fin 5)) i) ∈
        SingleHoleSubspace (V := Fin 5) (N := 4) ∧
      hubbardOp fig1cGraph fig1cParams
          (∑ i : Fin 5, A_sing i • flavorSingletState (N := 4) (OrderIso.refl (Fin 5)) i) =
        flavorBalancedGroundEnergy fig1cGraph fig1cParams (OrderIso.refl (Fin 5)) •
          (∑ i : Fin 5, A_sing i • flavorSingletState (N := 4) (OrderIso.refl (Fin 5)) i) := by
  obtain ⟨A_sing, hpos, hmem, heig, _, _⟩ :=
    subgraph_ground_state_flavor_singlet (N := 4) (by simp) fig1cGraph fig1cParams
      (OrderIso.refl (Fin 5)) fig1c_cycleChord_connectivity
  exact ⟨A_sing, hpos, hmem, heig⟩

/-- Uniform unit-hopping, zero-potential Hubbard parameters on `K_4` (Fig. 1(d)). -/
noncomputable def fig1dParams : HubbardParams (⊤ : SimpleGraph (Fin 4)) where
  t i j := if i ≠ j then 1 else 0
  t_symm i j := by simp [ne_comm]
  t_pos {i j} hij := by simp only [SimpleGraph.top_adj] at hij; simp [hij]
  t_zero_of_not_adj {i j} hij := by simp only [SimpleGraph.top_adj, not_not] at hij; simp [hij]
  Vpot _ := 0

/-- **Fig. 1(d)**: On uniform `K_4` (`N = 3`, `t = 1`, `Vpot = 0`), the unique single-hole ground
state of `hubbardOp (⊤ : SimpleGraph (Fin 4)) fig1dParams` has ground-state energy `E₀ = -3` and
uniform amplitudes `A_sing i = A_sing 0` (proportional to `∑ i, |i, FS⟩`). -/
theorem fig1d_K4_uniform_ground_state :
    let e4 := OrderIso.refl (Fin 4)
    let ψ₀ : FockSpace (Fin 4) 3 := ∑ i : Fin 4, flavorSingletState e4 i
    hubbardOp (⊤ : SimpleGraph (Fin 4)) fig1dParams ψ₀ = (-3 : ℝ) • ψ₀ ∧
      flavorBalancedGroundEnergy (⊤ : SimpleGraph (Fin 4)) fig1dParams e4 = -3 ∧
      ∃ A_sing : Fin 4 → ℝ, (∀ i, 0 < A_sing i) ∧ (∀ i, A_sing i = A_sing 0) ∧
        (∀ ψ ∈ SingleHoleSubspace (V := Fin 4) (N := 3),
          (-3 : ℝ) * fockInner ψ ψ ≤ fockInner ψ (hubbardOp _ fig1dParams ψ)) ∧
        (∀ ψ ∈ SingleHoleSubspace (V := Fin 4) (N := 3),
          hubbardOp _ fig1dParams ψ = (-3 : ℝ) • ψ → ∃ c : ℝ, ψ = c • ψ₀) := by
  classical
  intro e4 ψ₀
  have hmul : tightBindingMatrix (⊤ : SimpleGraph (Fin 4)) fig1dParams.t e4 *ᵥ (fun _ ↦ 1) =
      (-3 : ℝ) • (fun _ ↦ 1) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, tightBindingMatrix_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, SimpleGraph.top_adj, fig1dParams]
    fin_cases i <;> simp [e4, Fin.sum_univ_four] <;> norm_num
  have hact : hubbardOp (⊤ : SimpleGraph (Fin 4)) fig1dParams ψ₀ = (-3 : ℝ) • ψ₀ := by
    have hsum := hubbardOp_sum_flavorSingletState_of_Vpot_zero fig1dParams (fun _ ↦ rfl) e4
      (fun _ ↦ 1)
    simp only [one_smul] at hsum
    rw [hsum, hmul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.smul_sum]
    rfl
  obtain ⟨A_sing, hA_pos, _, hΨ_eig, hray, huniq⟩ :=
    subgraph_ground_state_flavor_singlet (N := 3) (by simp) (⊤ : SimpleGraph (Fin 4))
      fig1dParams e4 fig1a_K4_connectivity
  let Ψ_sing := ∑ i : Fin 4, A_sing i • flavorSingletState e4 i
  have hinner_pos : 0 < fockInner ψ₀ Ψ_sing := by
    have hval : fockInner ψ₀ Ψ_sing = ∑ i : Fin 4, A_sing i := by
      simp only [ψ₀, Ψ_sing, fockInner_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fockInner_sum_right, Finset.sum_eq_single i]
      · rw [fockInner_smul_right, flavorSingletState_inner, ite_eq_left rfl, mul_one]
      · intro j _ hji
        rw [fockInner_smul_right, flavorSingletState_inner, ite_eq_right hji.symm, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    rw [hval]
    exact Finset.sum_pos (fun i _ ↦ hA_pos i) Finset.univ_nonempty
  have hE₀ : flavorBalancedGroundEnergy (⊤ : SimpleGraph (Fin 4)) fig1dParams e4 = -3 := by
    have hsymm := fockInner_hubbardOp_symm (⊤ : SimpleGraph (Fin 4)) fig1dParams ψ₀ Ψ_sing
    rw [hact, hΨ_eig, fockInner_smul_left, fockInner_smul_right] at hsymm
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp (by linear_combination -hsymm)).resolve_right
      hinner_pos.ne')
  have hψ₀_mem : ψ₀ ∈ SingleHoleSubspace (V := Fin 4) (N := 3) :=
    Submodule.sum_mem _ fun i _ ↦ flavorSingletState_mem_singleHoleSubspace e4 i
  obtain ⟨c, hc⟩ := huniq ψ₀ hψ₀_mem (by rw [hE₀]; exact hact)
  have hcoeff : ∀ i : Fin 4, 1 = c * A_sing i := fun i ↦ by
    have hi := congr_arg (fun χ ↦ fockInner (flavorSingletState e4 i) χ) hc
    have hL : fockInner (flavorSingletState e4 i) ψ₀ = 1 := by
      simp only [ψ₀, fockInner_sum_right]
      rw [Finset.sum_eq_single i]
      · rw [flavorSingletState_inner, ite_eq_left rfl]
      · intro j _ hji; rw [flavorSingletState_inner, ite_eq_right hji.symm]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hR : fockInner (flavorSingletState e4 i) (c • Ψ_sing) = c * A_sing i := by
      rw [fockInner_smul_right, fockInner_sum_right, Finset.sum_eq_single i]
      · rw [fockInner_smul_right, flavorSingletState_inner, ite_eq_left rfl, mul_one]
      · intro j _ hji
        rw [fockInner_smul_right, flavorSingletState_inner, ite_eq_right hji.symm, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by have := hcoeff 0; rw [hc0, zero_mul] at this; norm_num at this
  refine ⟨hact, hE₀, A_sing, hA_pos, fun i ↦ ?_, fun ψ hψ ↦ ?_, fun ψ hψ heig ↦ ?_⟩
  · have h1 := hcoeff i
    have h0 := hcoeff 0
    exact mul_left_cancel₀ hc_ne (h1.symm.trans h0)
  · simpa only [hE₀] using hray ψ hψ
  · obtain ⟨d, hd⟩ := huniq ψ hψ (by rw [hE₀]; exact heig)
    have hΨ_eq : Ψ_sing = c⁻¹ • ψ₀ := by
      rw [hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    dsimp only [Ψ_sing] at hΨ_eq
    exact ⟨d * c⁻¹, by rw [hd, hΨ_eq, smul_smul]⟩

end Fig1Examples

section CompleteBlockConnectivity

/-- Any `(N + 1)`-site complete block `B` (`∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v`) satisfies
single-hole connectivity under `BlockHopStep G N B`. -/
theorem blockHopStep_connected_of_complete {V : Type*} (G : SimpleGraph V) (N : ℕ) (B : Finset V)
    (hcomp : ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u ≠ v → G.Adj u v) (f g : Fin (N + 1) ≃ B) :
    Relation.ReflTransGen (BlockHopStep G N B) f g := by
  classical
  have hswap : ∀ (h : Fin (N + 1) ≃ B) (x : Fin (N + 1)),
      Relation.ReflTransGen (BlockHopStep G N B) h ((Equiv.swap 0 x).trans h) := by
    intro h x
    by_cases hx0 : x = 0
    · subst hx0; simpa using .refl
    · let a : Fin N := x.pred hx0
      have ha : a.succ = x := Fin.succ_pred x hx0
      refine Relation.ReflTransGen.single ⟨a, ?_, by rw [ha]⟩
      exact hcomp (h 0).2 (h a.succ).2 fun heq ↦
        Fin.succ_ne_zero a (h.injective (Subtype.ext heq)).symm
  have hfix0 : ∀ (n : ℕ) (h : Fin (N + 1) ≃ B),
      h 0 = g 0 → (Finset.univ.filter fun w : Fin (N + 1) ↦ h w ≠ g w).card ≤ n →
      Relation.ReflTransGen (BlockHopStep G N B) h g := by
    intro n
    induction n with
    | zero =>
      intro h _ hcard
      have hemp : (Finset.univ.filter fun w : Fin (N + 1) ↦ h w ≠ g w) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      obtain rfl : h = g := Equiv.ext fun w ↦ by
        by_contra hne
        have hmem : w ∈ Finset.univ.filter (fun u : Fin (N + 1) ↦ h u ≠ g u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro h hh0 hcard
      by_cases hhg : h = g
      · subst hhg; exact Relation.ReflTransGen.refl
      · obtain ⟨y, hy⟩ : ∃ y : Fin (N + 1), h y ≠ g y := by
          by_contra hall; push Not at hall; exact hhg (Equiv.ext hall)
        have hy0 : y ≠ 0 := fun h0 ↦ hy (h0 ▸ hh0)
        obtain ⟨z, hz⟩ := h.surjective (g y)
        have hz0 : z ≠ 0 := fun h0 ↦ hy0 (g.injective (hz.symm.trans (h0 ▸ hh0)))
        have hzy : z ≠ y := fun h0 ↦ hy (h0 ▸ hz)
        let h₁ : Fin (N + 1) ≃ B := (Equiv.swap 0 z).trans h
        let h₂ : Fin (N + 1) ≃ B := (Equiv.swap 0 y).trans h₁
        let h₃ : Fin (N + 1) ≃ B := (Equiv.swap 0 z).trans h₂
        have hh123 : Relation.ReflTransGen (BlockHopStep G N B) h h₃ :=
          ((hswap h z).trans (hswap h₁ y)).trans (hswap h₂ z)
        have h₃_apply : ∀ w : Fin (N + 1),
            h₃ w = h (Equiv.swap 0 z (Equiv.swap 0 y (Equiv.swap 0 z w))) := fun _ ↦ rfl
        have hh₃0 : h₃ 0 = g 0 := by
          rw [h₃_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz0 hzy,
            Equiv.swap_apply_right]
          exact hh0
        have hh₃y : h₃ y = g y := by
          rw [h₃_apply, Equiv.swap_apply_of_ne_of_ne hy0 hzy.symm, Equiv.swap_apply_right,
            Equiv.swap_apply_left]
          exact hz
        have hsub : (Finset.univ.filter fun w : Fin (N + 1) ↦ h₃ w ≠ g w) ⊆
            (Finset.univ.filter fun w : Fin (N + 1) ↦ h w ≠ g w).erase y := by
          intro w hw
          have hw_ne : h₃ w ≠ g w := (Finset.mem_filter.mp hw).2
          have hwy : w ≠ y := fun h0 ↦ hw_ne (h0 ▸ hh₃y)
          have hw0 : w ≠ 0 := fun h0 ↦ hw_ne (h0 ▸ hh₃0)
          refine Finset.mem_erase.mpr ⟨hwy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          by_cases hwz : w = z
          · subst hwz
            intro hgz
            exact hzy.symm (g.injective (hz.symm.trans hgz))
          · rwa [h₃_apply, Equiv.swap_apply_of_ne_of_ne hw0 hwz,
              Equiv.swap_apply_of_ne_of_ne hw0 hwy, Equiv.swap_apply_of_ne_of_ne hw0 hwz] at hw_ne
        have hy_mem : y ∈ Finset.univ.filter fun w : Fin (N + 1) ↦ h w ≠ g w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        have hcard₃ : (Finset.univ.filter fun w : Fin (N + 1) ↦ h₃ w ≠ g w).card ≤ n := by
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy_mem] at hle
          omega
        exact hh123.trans (ih h₃ hh₃0 hcard₃)
  obtain ⟨x, hx⟩ := f.surjective (g 0)
  let f' : Fin (N + 1) ≃ B := (Equiv.swap 0 x).trans f
  have hf'0 : f' 0 = g 0 := by simp [f', hx]
  exact (hswap f x).trans (hfix0 _ f' hf'0 le_rfl)

end CompleteBlockConnectivity

section Fig3HusimiTree

/-- The four tetrahedron blocks of the 13-site `SU(3)` Husimi tree in Fig. 3 (`arXiv:2307.09500v1`):
central tetrahedron `{0, 1, 2, 3}` and outer tetrahedra `{1, 4, 5, 6}`, `{2, 7, 8, 9}`,
`{3, 10, 11, 12}`. -/
@[expose] def fig3Block : Fin 4 → Finset (Fin 13)
  | 0 => {0, 1, 2, 3}
  | 1 => {1, 4, 5, 6}
  | 2 => {2, 7, 8, 9}
  | 3 => {3, 10, 11, 12}

/-- Decidable adjacency predicate for the 13-site Fig. 3 Husimi tree graph. -/
@[expose] def fig3Adj (u v : Fin 13) : Prop :=
  u ≠ v ∧ ∃ s : Fin 4, u ∈ fig3Block s ∧ v ∈ fig3Block s

instance : DecidableRel fig3Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ s : Fin 4, u ∈ fig3Block s ∧ v ∈ fig3Block s))

/-- The 13-site 4-tetrahedron `SU(3)` Husimi tree graph of Fig. 3. -/
@[expose] def fig3Graph : SimpleGraph (Fin 13) where
  Adj := fig3Adj
  symm := ⟨fun _ _ ⟨hne, s, hu, hv⟩ ↦ ⟨hne.symm, s, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Every edge of `fig3Graph` lies in a unique block of `fig3Block`. -/
theorem fig3_edge_unique_block {u v : Fin 13} (h : fig3Graph.Adj u v) :
    ∃! s : Fin 4, u ∈ fig3Block s ∧ v ∈ fig3Block s := by
  obtain ⟨hne, s₀, hu₀, hv₀⟩ := h
  refine ⟨s₀, ⟨hu₀, hv₀⟩, fun s ⟨hu, hv⟩ ↦ ?_⟩
  have huniq : ∀ a b : Fin 13, ∀ s₁ s₂ : Fin 4,
      a ≠ b → a ∈ fig3Block s₁ → b ∈ fig3Block s₁ → a ∈ fig3Block s₂ → b ∈ fig3Block s₂ →
      s₁ = s₂ := by decide
  exact huniq u v s s₀ hne hu hv hu₀ hv₀

private lemma fig3_incidence_connected : (incidenceGraph fig3Block).Connected := by
  have hreach_s : ∀ s : Fin 4,
      (incidenceGraph fig3Block).Reachable (Sum.inl 0) (Sum.inl s) := by
    intro s
    fin_cases s
    · exact .refl _
    · exact (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inl_inr fig3Block 0 1).mpr (by decide))).trans
        (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inr_inl fig3Block 1 1).mpr (by decide)))
    · exact (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inl_inr fig3Block 0 2).mpr (by decide))).trans
        (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inr_inl fig3Block 2 2).mpr (by decide)))
    · exact (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inl_inr fig3Block 0 3).mpr (by decide))).trans
        (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inr_inl fig3Block 3 3).mpr (by decide)))
  have hreach_0 : ∀ x : Fin 4 ⊕ Fin 13,
      (incidenceGraph fig3Block).Reachable (Sum.inl 0) x := by
    rintro (s | v)
    · exact hreach_s s
    · have hex : ∃ s : Fin 4, v ∈ fig3Block s := by
        revert v; decide
      obtain ⟨s, hv⟩ := hex
      exact (hreach_s s).trans (SimpleGraph.Adj.reachable
        ((incidenceGraph_adj_inl_inr fig3Block s v).mpr hv))
  exact ⟨fun x y ↦ (hreach_0 x).symm.trans (hreach_0 y)⟩

/-- The bipartite block-incidence graph of `fig3Block` is a tree. -/
theorem fig3_incidence_isTree : (incidenceGraph fig3Block).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨fig3_incidence_connected, ?_⟩
  have hcard_verts : Nat.card (Fin 4 ⊕ Fin 13) = 17 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcard_edges : Nat.card (incidenceGraph fig3Block).edgeSet = 16 := by
    rw [show Nat.card (incidenceGraph fig3Block).edgeSet =
        (incidenceGraph fig3Block).edgeSet.ncard from rfl,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hbij : (incidenceGraph fig3Block).edgeFinset.card =
        Fintype.card (Σ s : Fin 4, fig3Block s) := by
      symm
      refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2.1)) ?_ ?_ ?_
      · intro p _
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact p.2.2
      · rintro ⟨s₁, v₁⟩ _ ⟨s₂, v₂⟩ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inl.inj h1; obtain rfl := Subtype.ext (Sum.inr.inj h2); rfl
        · cases h1
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          rcases x with s | v <;> rcases y with s' | v'
          · simp at he
          · exact ⟨⟨s, ⟨v', he⟩⟩, Finset.mem_univ _, rfl⟩
          · exact ⟨⟨s', ⟨v, he⟩⟩, Finset.mem_univ _, Sym2.eq_swap⟩
          · simp at he
    rw [hbij, Fintype.card_sigma]
    have hsum : ∑ s : Fin 4, Fintype.card (fig3Block s) = 16 := by
      simp only [Fintype.card_coe]
      have hcard_blk : ∀ s : Fin 4, (fig3Block s).card = 4 := by decide
      simp [hcard_blk]
    exact hsum
  omega

/-- Subgraph tree structure `SubgraphTree fig3Graph 3` for the 13-site 4-tetrahedron `SU(3)`
Husimi tree of Fig. 3. -/
@[expose] noncomputable def fig3SubgraphTree : SubgraphTree fig3Graph 3 where
  numSubgraphs := 4
  one_le_numSubgraphs := by decide
  two_le_flavors := by decide
  block := fig3Block
  block_card := by decide
  edge_unique_block := fun h ↦ fig3_edge_unique_block h
  incidence_isTree := fig3_incidence_isTree
  block_connected s f g := blockHopStep_connected_of_complete fig3Graph 3 (fig3Block s)
    (fun _ hu _ hv huv ↦ ⟨huv, s, hu, hv⟩) f g

/-- Uniform unit-hopping, zero-potential Hubbard parameters on `fig3Graph` (Fig. 3). -/
noncomputable def fig3HubbardParams : HubbardParams fig3Graph where
  t u v := @ite _ (fig3Graph.Adj u v) (Classical.propDecidable _) 1 0
  t_symm u v := by
    by_cases h : fig3Graph.Adj u v
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  t_pos {u v} huv := by rw [ite_eq_left huv]; norm_num
  t_zero_of_not_adj {u v} huv := ite_eq_right huv
  Vpot _ := 0

/-- Uniform `t = 1`, `J = 1`, `K = 0`, `Vpot = 0` `SU(3)` `t`-`J` parameters on `fig3Graph`. -/
noncomputable def fig3TJParams : TJParams fig3Graph where
  t := fig3HubbardParams.t
  t_symm := fig3HubbardParams.t_symm
  t_pos := fig3HubbardParams.t_pos
  t_zero_of_not_adj := fig3HubbardParams.t_zero_of_not_adj
  Vpot _ := 0
  J u v := @ite _ (fig3Graph.Adj u v) (Classical.propDecidable _) 1 0
  J_symm u v := by
    by_cases h : fig3Graph.Adj u v
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]
  J_nonneg {u v} huv := by rw [ite_eq_left huv]; norm_num
  J_zero_of_not_adj {u v} huv := ite_eq_right huv
  K _ _ _ := 0
  K_symm _ _ _ := rfl
  K_nonneg _ _ _ := le_rfl
  K_zero_of_not_walk _ := rfl

/-- Joint non-vacuity of `subgraphTree_ground_state_fsc` on the Fig. 3 `SU(3)` Husimi tree. -/
theorem fig3_hubbard_ground_state :
    ∃ (E₀ : ℝ) (A : Fin 13 → ℝ), (∀ i, 0 < A i) ∧
      (let ψ₀ := ∑ i : Fin 13, A i • flavorSingletCovering fig3SubgraphTree
          (OrderIso.refl (Fin 13)) i
       ψ₀ ∈ TreeBalancedSubspace fig3SubgraphTree ∧
       ψ₀ ∈ SingleHoleSubspace (V := Fin 13) (N := 3) ∧
       ψ₀ ≠ 0 ∧
       hubbardOp fig3Graph fig3HubbardParams ψ₀ = E₀ • ψ₀) := by
  obtain ⟨E₀, A, hpos, hbal, hsingle, hne, heig, _, _, _⟩ :=
    subgraphTree_ground_state_fsc fig3SubgraphTree fig3HubbardParams (OrderIso.refl (Fin 13))
  exact ⟨E₀, A, hpos, hbal, hsingle, hne, heig⟩

/-- Joint non-vacuity of `tjModel_subgraphTree_ground_state` on the Fig. 3 `SU(3)` Husimi tree. -/
theorem fig3_tj_ground_state :
    ∃ (E₀ : ℝ) (A : Fin 13 → ℝ), (∀ i, 0 < A i) ∧
      (let ψ₀ := ∑ i : Fin 13, A i • flavorSingletCovering fig3SubgraphTree
          (OrderIso.refl (Fin 13)) i
       ψ₀ ∈ TreeBalancedSubspace fig3SubgraphTree ∧
       ψ₀ ∈ SingleHoleSubspace (V := Fin 13) (N := 3) ∧
       ψ₀ ≠ 0 ∧
       tjOp fig3Graph fig3TJParams ψ₀ = E₀ • ψ₀) := by
  obtain ⟨E₀, A, hpos, hbal, hsingle, hne, heig, _, _, _⟩ :=
    tjModel_subgraphTree_ground_state fig3SubgraphTree fig3TJParams (OrderIso.refl (Fin 13))
      (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun s {u v} hu hv huv ↦ by
        change @ite _ (fig3Graph.Adj u v) (Classical.propDecidable _) (1 : ℝ) 0 = 1
        exact ite_eq_left ⟨huv, s, hu, hv⟩)
      (fun {_ _ _} _ _ _ hK ↦ absurd rfl hK)
  refine ⟨E₀, A, hpos, hbal, hsingle, hne, ?_⟩
  have hψ_eq :
      (∑ i : Fin 13, A i • flavorSingletCovering fig3SubgraphTree (OrderIso.refl (Fin 13)) i) =
      ∑ i : Fin (3 * fig3SubgraphTree.numSubgraphs + 1),
        A i • flavorSingletCovering fig3SubgraphTree (OrderIso.refl (Fin 13)) i := rfl
  rw [hψ_eq]
  exact heig

private def fig3Neighbors : Fin 13 → Finset (Fin 13)
  | 0 => {1, 2, 3}
  | 1 => {0, 2, 3, 4, 5, 6}
  | 2 => {0, 1, 3, 7, 8, 9}
  | 3 => {0, 1, 2, 10, 11, 12}
  | 4 => {1, 5, 6}
  | 5 => {1, 4, 6}
  | 6 => {1, 4, 5}
  | 7 => {2, 8, 9}
  | 8 => {2, 7, 9}
  | 9 => {2, 7, 8}
  | 10 => {3, 11, 12}
  | 11 => {3, 10, 12}
  | 12 => {3, 10, 11}

private lemma fig3Graph_adj_iff_mem_neighbors (i j : Fin 13) :
    fig3Graph.Adj i j ↔ j ∈ fig3Neighbors i := by
  change fig3Adj i j ↔ j ∈ fig3Neighbors i
  revert i j; decide

/-- **Fig. 3 exact ground-state energy cubic and caption erratum witness**: on the 13-site
4-tetrahedron `SU(3)` Husimi tree with `t = 1`, `Vpot = 0`, the unique ground-state energy `E₀`
satisfies `(-E₀) ^ 3 - 4 * (-E₀) ^ 2 - 2 * (-E₀) + 6 = 0` and `-4.1326375 < E₀ < -4.1326374`,
strictly disproving the Fig. 3 caption value `-4.1326383`. -/
theorem fig3_ground_energy_cubic_and_erratum :
    ∃ E₀ : ℝ, ∃ A : Fin 13 → ℝ, (∀ i, 0 < A i) ∧
      hubbardOp fig3Graph fig3HubbardParams
          (∑ i : Fin 13, A i • flavorSingletCovering fig3SubgraphTree (OrderIso.refl (Fin 13)) i) =
        E₀ • ∑ i : Fin 13,
          A i • flavorSingletCovering fig3SubgraphTree (OrderIso.refl (Fin 13)) i ∧
      (-E₀) ^ 3 - 4 * (-E₀) ^ 2 - 2 * (-E₀) + 6 = 0 ∧
      -4.1326375 < E₀ ∧ E₀ < -4.1326374 ∧ E₀ ≠ -4.1326383 := by
  classical
  let p : ℝ → ℝ := fun x ↦ x ^ 3 - 4 * x ^ 2 - 2 * x + 6
  have ha_lt : p 4.1326374 < 0 := by norm_num [p]
  have hb_gt : 0 < p 4.1326375 := by norm_num [p]
  have hcont : ContinuousOn p (Set.Icc 4.1326374 4.1326375) := by fun_prop
  have hivt := intermediate_value_Icc (by norm_num : (4.1326374 : ℝ) ≤ 4.1326375) hcont
  obtain ⟨lam, hlam_mem, hlam_root⟩ := hivt ⟨ha_lt.le, hb_gt.le⟩
  have hlam_gt : 4.1326374 < lam := lt_of_le_of_ne hlam_mem.1 fun h ↦ by
    rw [h, hlam_root] at ha_lt; exact lt_irrefl 0 ha_lt
  have hlam_lt : lam < 4.1326375 := lt_of_le_of_ne hlam_mem.2 fun h ↦ by
    rw [← h, hlam_root] at hb_gt; exact lt_irrefl 0 hb_gt
  have hlam_pos : 0 < lam := by linarith
  have hlam_sub2 : 0 < lam - 2 := by linarith
  let w : Fin 13 → ℝ := fun i ↦
    if i = 0 then 3 / lam
    else if (i : ℕ) ≤ 3 then 1
    else 1 / (lam - 2)
  have hw_pos : ∀ i : Fin 13, 0 < w i := fun i ↦ by
    fin_cases i <;> simp only [w] <;> positivity
  let e13 := OrderIso.refl (Fin 13)
  have hmul_eq : ∀ i : Fin 13,
      ((-tightBindingMatrix fig3Graph fig3HubbardParams.t e13) *ᵥ w) i =
        ∑ j ∈ fig3Neighbors i, w j := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin 13,
        (-tightBindingMatrix fig3Graph fig3HubbardParams.t e13) i j * w j =
          if j ∈ fig3Neighbors i then w j else 0 := fun j ↦ by
      rw [Matrix.neg_apply, tightBindingMatrix_apply]
      have heq : fig3Graph.Adj (e13 i) (e13 j) = fig3Graph.Adj i j := rfl
      by_cases hadj : fig3Graph.Adj (e13 i) (e13 j)
      · have hadj' : fig3Graph.Adj i j := heq ▸ hadj
        rw [ite_eq_left hadj]
        dsimp only [fig3HubbardParams, e13, OrderIso.refl_apply]
        rw [ite_eq_left hadj', neg_neg, one_mul,
          ite_eq_left ((fig3Graph_adj_iff_mem_neighbors i j).mp hadj')]
      · have hadj' : ¬ fig3Graph.Adj i j := fun h ↦ hadj (heq.symm ▸ h)
        rw [ite_eq_right hadj, neg_zero, zero_mul,
          ite_eq_right fun hm ↦ hadj' ((fig3Graph_adj_iff_mem_neighbors i j).mpr hm)]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hw_eig : (-tightBindingMatrix fig3Graph fig3HubbardParams.t e13) *ᵥ w = lam • w := by
    ext i
    rw [hmul_eq i, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp only [fig3Neighbors, w, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    all_goals norm_num
    all_goals field_simp [hlam_pos.ne', hlam_sub2.ne']
    all_goals linarith [hlam_root]
  obtain ⟨E₀, A, hA_pos, _, _, _, heig, _, _, _⟩ :=
    subgraphTree_ground_state_fsc fig3SubgraphTree fig3HubbardParams e13
  obtain ⟨_, _, htight⟩ := subgraphTree_ground_energy_eq_tightBinding fig3SubgraphTree
    fig3HubbardParams (fun _ ↦ rfl) e13 hA_pos heig
  obtain ⟨hE₀, _⟩ := htight hw_pos hw_eig
  refine ⟨E₀, A, hA_pos, heig, ?_, ?_, ?_, ?_⟩
  · simpa [p, hE₀] using hlam_root
  · linarith
  · linarith
  · linarith

end Fig3HusimiTree

end Papers.arxiv_2307_09500
